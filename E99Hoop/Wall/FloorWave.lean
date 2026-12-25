module

public import E99Hoop.Wall.FloorTri
public import E99Hoop.Interfaces.Wave

@[expose] public section

/-!
# The floor of `c_*`, 3: the wave (Lean push HWALL, helper L)

`wave_le`: the excess of the family `fam 𝒯 s N D` is at least `b (N - 7) - C (D + 1)`.
The bounded function `f` of `Wave.turned` is subtracted below the wall (`Φ' = Φ - (F q - F p)`, `F = f` in the lattice below, 0 elsewhere). This changes no sum round a
triangle, and makes `Φ'` vanish on the unit steps of the lattice below. The boundary edges of the family (`edge_cases`) are: near the two ends (at most `C (D + 1)`),
unit steps of the lattice below (`Φ' = 0`), or steps `-(1, 0)` on the row at height `5·√3/2` of the lattice above, each worth `⟨P, (0, -1)⟩ ≥ b`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Floor

noncomputable section

variable {M : Set ℝ²} {o : ℝ²} {D₁ s N D : ℝ} {A : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem tilt_pos : 0 < tiltDist (π / 6) 0 := by
  have hp := Real.pi_pos
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h => ?_
  rw [tiltDist, eq_comm, norm_eq_zero, sub_zero, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have h2 : (2 * n : ℝ) = 1 := by
    have : π * (2 * n - 1) = 0 := by linear_combination 6 * hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem admissible_of_triOf {T : Finset ℝ²} {a b c : ℝ²} (h : TriOf T a b c) (hA : AdmissibleF T) : Admissible a b c := by
  obtain ⟨p, q, r, hT, h1, h2, h3, O, ρ, hρ, hp, hq, hr⟩ := hA
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have side : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    rw [← Finset.mem_coe, hT] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | (rw [dist_comm]; assumption)
  have circ : ∀ x ∈ T, dist x O = ρ := by
    intro x hx
    rw [← Finset.mem_coe, hT] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨side a h.ha b h.hb hab, side b h.hb c h.hc hbc, side c h.hc a h.ha hca, O, ρ, hρ, circ a h.ha, circ b h.hb, circ c h.hc⟩

/-- The tables of the row's lattice: two triangles across an edge, one below and one above the row 5. -/
theorem table_up {k k' : ℕ} (hk : k < 6) (hk' : k' < 6) {j : ℤ} (h0 : ux k = ux (k' + 1)) (h1 : uy k = uy (k' + 1))
    (h2 : 3 * j + (uy k + uy (k + 1)) < 15) (h3 : 15 ≤ 3 * j + (uy k' + uy (k' + 1))) : k = 3 := by
  interval_cases k <;> interval_cases k' <;> simp only [ux, uy] at h0 h1 h2 h3 <;> omega

theorem cen_up_int {j S : ℤ} : (j : ℝ) * (√3 / 2) + (S : ℝ) / 3 * (√3 / 2) < 5 * (√3 / 2) ↔ 3 * j + S < 15 := by
  have h3 := s3_pos
  have h4 : (j : ℝ) * (√3 / 2) + (S : ℝ) / 3 * (√3 / 2) < 5 * (√3 / 2) ↔ (3 * j + S : ℝ) < 15 := by
    constructor <;> intro h <;> nlinarith
  rw [h4]
  exact_mod_cast Iff.rfl

/-- Unit steps in coordinates. -/
theorem nbr_up_inj {a : ℝ²} {k l : ℕ} (hk : k < 7) (hl : l < 7) (h : nbr 0 a k = nbr 0 a l) : ux k = ux l ∧ uy k = uy l := by
  have h3 := s3_pos
  have e0 := congrArg (fun p : ℝ² => p 0) h
  have e1 := congrArg (fun p : ℝ² => p 1) h
  simp only [(nbr_up a hk).1, (nbr_up a hk).2, (nbr_up a hl).1, (nbr_up a hl).2] at e0 e1
  constructor
  · have : (ux k : ℝ) = ux l := by linarith
    exact_mod_cast this
  · have : (uy k : ℝ) = uy l := by
      have h5 : ((uy k : ℝ) - uy l) * (√3 / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
    exact_mod_cast this

/-- **The boundary edges of the family.** -/
theorem edge_cases (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) {a b : ℝ²} (he : (a, b) ∈ bdry (fam 𝒯 s N D)) :
    (|a 0 - s| ≤ 3 ∨ |a 0 - (s + N)| ≤ 3) ∨
      (a 1 < -D₁ ∧ b 1 < -D₁ ∧ a ∈ unitLattice (π / 6) o ∧ b ∈ unitLattice (π / 6) o ∧ dist a b = 1) ∨
      (0 < a 1 ∧ 0 < b 1 ∧ a ∈ unitLattice 0 0 ∧ b = nbr 0 a 3) := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  obtain ⟨⟨T, hT, c, h1⟩, h2⟩ := (ht.del.mem_bdry fam_sub).1 he
  change TriOf T a b c at h1
  obtain ⟨ha, haM, -⟩ := fam_vertex ht hD0 hT h1.ha
  obtain ⟨-, hbM, -⟩ := fam_vertex ht hD0 hT h1.hb
  obtain ⟨hT1, t1, t2, t3, t4⟩ := mem_fam.1 hT
  obtain ⟨n0, n1⟩ := cen_near h1 (fam_adm ht hD0 hT) h1.ha
  obtain ⟨T', hT', d, h1'⟩ := ht.del.exists_across_of_cover hT1 h1 (left_mem_segment ℝ a b) fun x hx => by
    obtain ⟨y, hy, hd⟩ := hF.cov x
    refine ⟨y, ht.near a ha y hy ?_, hd⟩
    rw [dist_comm] at hd
    linarith [dist_triangle y x a]
  have hnot := h2 T' hT' d h1'
  obtain ⟨m0, m1⟩ := cen_near h1' (ht.adm_vertex hT' h1'.hb ha) h1'.hb
  rw [abs_le] at n0 n1 m0 m1
  by_cases k1 : s ≤ centroid T' 0
  swap
  · left; left
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, m0.1, m0.2]
  by_cases k2 : centroid T' 0 < s + N
  swap
  · left; right
    rw [abs_le]
    constructor <;> linarith [n0.1, n0.2, m0.1, m0.2]
  right
  by_cases k3 : -(D + 1 / 4) < centroid T' 1
  · right
    have k4 : 5 * (√3 / 2) ≤ centroid T' 1 := by
      by_contra hlt
      exact hnot (mem_fam.2 ⟨hT', k1, k2, k3, not_le.1 hlt⟩)
    have a2 : 2.99 ≤ a 1 := by linarith [m1.2]
    obtain ⟨j, hj⟩ := up_height hF haM (by linarith)
    have j4 : 4 ≤ j := by
      by_contra hlt
      have : (j : ℝ) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
      have hhi := s3_hi
      nlinarith
    have j4' : (4 : ℝ) ≤ j := by exact_mod_cast j4
    have a3 : 3 ≤ a 1 := by nlinarith
    obtain ⟨k, hk, s1⟩ := up_struct hF ht hT1 h1.ha ha a3
    obtain ⟨k', hk', s2⟩ := up_struct hF ht hT' h1'.hb ha a3
    obtain ⟨u1, -⟩ := h1.unique_first s1
    obtain ⟨-, u2⟩ := h1'.rotate.unique_first s2
    obtain ⟨x1, x2⟩ := nbr_up_inj (a := a) (by omega : k < 7) (by omega : k' + 1 < 7) (u1.trans u2.symm)
    rw [(cen_up hk s1).2, hj, cen_up_int] at t4
    rw [(cen_up hk' s2).2, hj, ← not_lt, cen_up_int, not_lt] at k4
    have hk3 := table_up hk hk' x1 x2 t4 k4
    subst hk3
    refine ⟨by linarith, ?_, (hF.up a (by linarith)).1 haM, u1.symm⟩
    rw [← u1, (nbr_up a (by norm_num)).2]
    simp only [uy]
    push_cast
    linarith
  · left
    have a2 : a 1 < -(D₁ + 3) := by linarith [m1.1]
    obtain ⟨k, hk, s1⟩ := low_struct hF ht hT1 h1.ha ha a2
    obtain ⟨u1, -⟩ := h1.unique_first s1
    have hd : dist a b = 1 := by rw [← u1, dist_comm, dist_nbr]
    have hb1 := (abs_le.1 ((abs_sub1_le a b).trans hd.le)).1
    exact ⟨by linarith, by linarith, (hF.low a (by linarith)).1 haM, (hF.low b (by linarith)).1 hbM, hd⟩

/-- Each interior site of the row 5 gives a boundary edge. -/
theorem top_edge (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) {a : ℝ²} (ha : a ∈ unitLattice 0 0) (ha1 : a 1 = 5 * (√3 / 2))
    (h0 : s + 3 ≤ a 0) (h1 : a 0 ≤ s + N - 3) : (a, nbr 0 a 3) ∈ bdry (fam 𝒯 s N D) := by
  have h30 := s3_pos
  have hlo := s3_lo
  have hhi := s3_hi
  have hb : a ∈ box s N D := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have haM : a ∈ M := (hF.up a (by linarith)).2 ha
  have hm := up_match hF ht haM hb (by linarith)
  refine (ht.del.mem_bdry fam_sub).2 ⟨?_, ?_⟩
  · obtain ⟨T, hT, hs⟩ := exists_struct ht hm haM hb 3
    obtain ⟨c0, c1⟩ := cen_up (by norm_num) hs
    simp only [ux, uy] at c0 c1
    push_cast at c0 c1
    refine ⟨T, mem_fam.2 ⟨hT, ?_, ?_, ?_, ?_⟩, _, hs⟩
    · rw [c0]; linarith
    · rw [c0]; linarith
    · rw [c1]; linarith
    · rw [c1]; linarith
  · intro T hT d hd hTf
    obtain ⟨k, hk, s2⟩ := struct_of_match ht hm hT hd.hb hb
    obtain ⟨-, u2⟩ := hd.rotate.unique_first s2
    obtain ⟨x1, x2⟩ := nbr_up_inj (a := a) (by omega : k + 1 < 7) (by norm_num : 3 < 7) u2
    have hk2 : k = 2 := by
      interval_cases k <;> simp only [ux, uy] at x1 x2 <;> omega
    subst hk2
    have c1 := (cen_up (by norm_num) s2).2
    simp only [uy] at c1
    push_cast at c1
    have := (mem_fam.1 hTf).2.2.2.2
    rw [c1] at this
    linarith

theorem card_ints (x y : ℝ) : y - x - 1 ≤ ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) := by
  rw [Int.card_Icc]
  have h1 := Int.ceil_lt_add_one x
  have h2 := Int.lt_floor_add_one y
  have h3 : ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) ≤ ((⌊y⌋ + 1 - ⌈x⌉).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
  push_cast at h3
  linarith

/-- The sites of row `r` with whole-number coordinates. -/
def rowPt (r : ℕ) (m : ℤ) : ℝ² := !₂[(m : ℝ) + r / 2, r * (√3 / 2)]

@[simp] theorem rowPt_zero (r : ℕ) (m : ℤ) : rowPt r m 0 = m + r / 2 := by simp [rowPt]
@[simp] theorem rowPt_one (r : ℕ) (m : ℤ) : rowPt r m 1 = r * (√3 / 2) := by simp [rowPt]

theorem rowPt_mem (r : ℕ) (m : ℤ) : rowPt r m ∈ unitLattice 0 0 := mem_L0.2 ⟨m, r, by simp, by simp⟩

theorem rowPt_inj (r : ℕ) : Function.Injective (rowPt r) := by
  intro m m' h
  have := congrArg (fun p : ℝ² => p 0) h
  simp only [rowPt_zero, add_left_inj] at this
  exact_mod_cast this

open Classical in
/-- Few boundary edges near the two ends. -/
theorem side_card (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD0 : 0 ≤ D) :
    (((bdry (fam 𝒯 s N D)).filter fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3).card : ℝ) ≤ 34000 * (D + 1) := by
  set S := (bdry (fam 𝒯 s N D)).filter fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3 with hS
  have hAs : Sep (A : Set ℝ²) := hF.sep.mono fun y hy => ht.sub y (Finset.mem_coe.1 hy)
  have fact : ∀ e ∈ S, e.1 ∈ A ∧ e.2 ∈ A ∧ dist e.1 e.2 ≤ 2 ∧ -D - 19 / 12 < e.1 1 ∧ e.1 1 < 5.67 := by
    intro e he
    obtain ⟨⟨T, hT, c, h1⟩, -⟩ := (ht.del.mem_bdry fam_sub).1 (Finset.mem_filter.1 he).1
    obtain ⟨-, -, -, -, h5, h6⟩ := fam_vertex ht hD0 hT h1.ha
    have hsub := (ht.del.dtri (fam_sub hT)).sub
    exact ⟨hsub h1.ha, hsub h1.hb, (fam_adm ht hD0 hT).dist_le_two h1.ha h1.hb, h5, h6⟩
  -- the second points for one first point
  have fib : ∀ a ∈ S.image Prod.fst, (S.filter fun e => e.1 = a).card ≤ 81 := by
    intro a _
    have hinj : (S.filter fun e => e.1 = a).card ≤ (A.filter fun b => dist a b ≤ 2).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro e he
        obtain ⟨he1, rfl⟩ := Finset.mem_filter.1 he
        obtain ⟨-, f2, f3, -⟩ := fact e he1
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨f2, f3⟩)
      · intro e he e' he' h
        exact Prod.ext ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm) h
    have hr := card_rect_le (F := A.filter fun b => dist a b ≤ 2) (hAs.mono fun y hy => (Finset.mem_filter.1 hy).1)
      (x := a 0 - 2) (y := a 1 - 2) (a := 4) (c := 4) (by norm_num) (by norm_num) (by
        intro p hp
        have hd := (Finset.mem_filter.1 hp).2
        have h0 := abs_le.1 ((abs_sub0_le a p).trans hd)
        have h1 := abs_le.1 ((abs_sub1_le a p).trans hd)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2])
    have hr' : (A.filter fun b => dist a b ≤ 2).card ≤ 81 := by
      have : ((A.filter fun b => dist a b ≤ 2).card : ℝ) ≤ 81 := by linarith
      exact_mod_cast this
    exact hinj.trans hr'
  -- the first points
  have part : ∀ x : ℝ, ((A.filter fun a => |a 0 - x| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) ≤ 13 * (2 * (D + 7.5) + 1) := by
    intro x
    have hr := card_rect_le (F := A.filter fun a => |a 0 - x| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67)
      (hAs.mono fun y hy => (Finset.mem_filter.1 hy).1)
      (x := x - 3) (y := -D - 19 / 12) (a := 6) (c := D + 7.5) (by norm_num) (by linarith) (by
        intro p hp
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
        rw [abs_le] at h1
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2])
    linarith
  have img : ((S.image Prod.fst).card : ℝ) ≤ 26 * (2 * (D + 7.5) + 1) := by
    have h1 : S.image Prod.fst ⊆ (A.filter fun a => |a 0 - s| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67) ∪
        (A.filter fun a => |a 0 - (s + N)| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67) := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨f1, -, -, f4, f5⟩ := fact e he
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨f1, h, f4, f5⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨f1, h, f4, f5⟩)
    have h2 : ((S.image Prod.fst).card : ℝ) ≤ ((A.filter fun a => |a 0 - s| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) +
        ((A.filter fun a => |a 0 - (s + N)| ≤ 3 ∧ -D - 19 / 12 < a 1 ∧ a 1 < 5.67).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith [part s, part (s + N)]
  have h1 : (S.card : ℝ) ≤ 81 * ((S.image Prod.fst).card : ℝ) := by exact_mod_cast Finset.card_le_mul_card_image S 81 fib
  linarith

/-- **The wave through the family.** -/
theorem wave_le {b C : ℝ} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} (hW : Wave 0 0 Φ P C) (hb : 0 ≤ b) (hP : b ≤ inner ℝ P !₂[(0 : ℝ), -1])
    (hF : Filled M o D₁) (ht : Tri M s N D A 𝒯) (hD : D₁ + 6 ≤ D) :
    b * (N - 7) - (C + 2 * (C / tiltDist (π / 6) 0)) * (34000 * (D + 1)) ≤ ∑ T ∈ fam 𝒯 s N D, exF T := by
  classical
  have h30 := s3_pos
  have hD0 : 0 ≤ D := by linarith [hF.pos]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hW.bdd 0 0 (by rw [dist_self]; norm_num))
  set Cf := C / tiltDist (π / 6) 0 with hCf
  have hCf0 : 0 ≤ Cf := div_nonneg hC tilt_pos.le
  obtain ⟨f, hf, hΦf⟩ := hW.turned (π / 6) o tilt_pos
  set F : ℝ² → ℝ := fun p => if p 1 < -D₁ then f p else 0 with hFdef
  have hFb : ∀ p, |F p| ≤ Cf := by
    intro p
    simp only [hFdef]
    split_ifs
    · exact hf p
    · rwa [abs_zero]
  set G : ℝ² → ℝ² → ℝ := fun p q => Φ p q - (F q - F p) with hG
  have hGodd : ∀ p q, G q p = -G p q := by
    intro p q
    simp only [hG, hW.odd p q]
    ring
  have hGb : ∀ p q, dist p q ≤ 2 → -(C + 2 * Cf) ≤ G p q := by
    intro p q hd
    have h1 := abs_le.1 (hW.bdd p q hd)
    have h2 := abs_le.1 (hFb p)
    have h3 := abs_le.1 (hFb q)
    simp only [hG]
    linarith [h1.1, h2.1, h3.2]
  -- the sum over the triangles
  have up : ∑ e ∈ bdry (fam 𝒯 s N D), G e.1 e.2 ≤ ∑ T ∈ fam 𝒯 s N D, exF T := by
    rw [← ht.del.sum_dE_eq_sum_bdry fam_sub G hGodd]
    refine Finset.sum_le_sum fun T hT => ?_
    obtain ⟨x, y, z, h1⟩ := ht.del.exists_triOf (fam_sub hT)
    rw [h1.sum_dE G, exF_eq h1.1]
    have h2 := hW.cond x y z (admissible_of_triOf h1 (fam_adm ht hD0 hT)) h1.2
    simp only [hG]
    linarith
  set β : ℝ := inner ℝ P !₂[(0 : ℝ), -1] with hβ
  have hJ : ∀ a : ℝ², J (nbr 0 a 3 - a) = !₂[(0 : ℝ), -1] := by
    intro a
    obtain ⟨e0, e1⟩ := nbr_up a (by norm_num : 3 < 7)
    simp only [ux, uy] at e0 e1
    push_cast at e0 e1
    apply ext2
    · rw [J_zero_coord, PiLp.sub_apply, e1]
      simp
    · rw [J_one_coord, PiLp.sub_apply, e0]
      simp
  have hGtop : ∀ a : ℝ², a ∈ unitLattice 0 0 → 0 < a 1 → G a (nbr 0 a 3) = β := by
    intro a ha ha1
    have e1 := (nbr_up a (by norm_num : 3 < 7)).2
    simp only [uy, Int.cast_zero, zero_mul, add_zero] at e1
    have hn : nbr 0 a 3 ∈ unitLattice 0 0 := by
      have := nbr_mem 0 a 3
      rwa [unitLattice_eq_of_mem ha] at this
    have h1 := hW.frame a ha _ hn (by rw [dist_comm, dist_nbr])
    have hp := hF.pos
    simp only [hG, hFdef]
    rw [if_neg (by rw [e1]; linarith), if_neg (by linarith), h1, hJ]
    ring
  -- the edges on the row 5
  set I := Finset.Icc ⌈s + 1 / 2⌉ ⌊s + N - 11 / 2⌋ with hI
  set Etop : Finset (ℝ² × ℝ²) := I.image fun m => (rowPt 5 m, nbr 0 (rowPt 5 m) 3) with hE
  have hEb : Etop ⊆ bdry (fam 𝒯 s N D) := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hm
    have m1' := Int.ceil_le.1 m1
    have m2' := Int.le_floor.1 m2
    refine top_edge hF ht hD0 (rowPt_mem 5 m) (by rw [rowPt_one]; norm_num) ?_ ?_ <;> rw [rowPt_zero] <;> push_cast <;> linarith
  have hEc : N - 7 ≤ (Etop.card : ℝ) := by
    rw [hE, Finset.card_image_of_injective _ fun m m' h => rowPt_inj 5 (congrArg Prod.fst h)]
    have := card_ints (s + 1 / 2) (s + N - 11 / 2)
    rw [← hI] at this
    linarith
  have sTop : ∑ e ∈ Etop, G e.1 e.2 = Etop.card * β := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun e he => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 he
    refine hGtop _ (rowPt_mem 5 m) ?_
    rw [rowPt_one]
    positivity
  have sRest : -(C + 2 * Cf) * (34000 * (D + 1)) ≤ ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, G e.1 e.2 := by
    set p : ℝ² × ℝ² → Prop := fun e => |e.1 0 - s| ≤ 3 ∨ |e.1 0 - (s + N)| ≤ 3 with hp
    have h1 : ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, (if p e then -(C + 2 * Cf) else 0) ≤ ∑ e ∈ bdry (fam 𝒯 s N D) \ Etop, G e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have he1 := (Finset.mem_sdiff.1 he).1
      obtain ⟨⟨T, hT, c, h1⟩, -⟩ := (ht.del.mem_bdry fam_sub).1 he1
      split_ifs with hpe
      · exact hGb _ _ ((fam_adm ht hD0 hT).dist_le_two h1.ha h1.hb)
      · rcases edge_cases hF ht hD (a := e.1) (b := e.2) he1 with h | ⟨q1, q2, q3, q4, q5⟩ | ⟨q1, -, q3, q4⟩
        · exact absurd h hpe
        · have h2 := hΦf e.1 q3 e.2 q4 q5
          simp only [hG, hFdef]
          rw [if_pos q1, if_pos q2, h2]
          linarith
        · rw [q4, hGtop _ q3 q1]
          linarith
    refine le_trans ?_ h1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : (((bdry (fam 𝒯 s N D) \ Etop).filter p).card : ℝ) ≤ 34000 * (D + 1) := by
      refine le_trans ?_ (side_card hF ht hD0)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C + 2 * Cf by positivity)
    linarith
  have hsplit := Finset.sum_sdiff (f := fun e : ℝ² × ℝ² => G e.1 e.2) hEb
  have h4 : b * (N - 7) ≤ Etop.card * β :=
    (mul_le_mul_of_nonneg_left hEc hb).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _))
  linarith

end

end E99Hoop.Floor
