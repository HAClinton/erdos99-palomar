module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# Lemma 4.7, first half: a valid list of windows makes a wall (Lean push HWALL, helper C)

Text: `CHAIN2_repaired.md`, section 4.4, the proof of Lemma 4.7 up to "So `X` is a wall". The lattice is `unitLattice τ 0`, the depth of `p` is `-p 1`. A placement
is a window `i` and a site `p` with `lo < -p 1 ≤ hi` (`anchors`). `listWall τ W` is the set of the sites of depth > 0 that no placement takes out (`outPts`), with
the points that the placements put in (`newPts`).

* `listWall_isWall`: it is a wall, of skin depth `skin W`.
* `new_far_kept`, `new_far_new`: the two distances, used again by the count in `ListBound.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.ListWall

noncomputable section

/-- The sites at which the window `t` is placed. -/
def anchors (τ : ℝ) (t : Tmpl) : Set ℝ² := {p ∈ unitLattice τ 0 | t.lo < -p 1 ∧ -p 1 ≤ t.hi}

/-- The points put in. -/
def newPts {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set ℝ² := {x | ∃ i, ∃ p ∈ anchors τ (W i), ∃ a ∈ (W i).A, x = p + rot τ a}

/-- The sites taken out. -/
def outPts {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set ℝ² := {x | ∃ i, ∃ p ∈ anchors τ (W i), ∃ z ∈ (W i).Z, x = p + rot τ (site0 z)}

/-- The wall of the list `W`. -/
def listWall {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set ℝ² := {p | p ∈ unitLattice τ 0 ∧ p 1 < 0 ∧ p ∉ outPts τ W} ∪ newPts τ W

theorem rot_site0 (τ : ℝ) (c : ℤ × ℤ) : rot τ (site0 c) = (c.1 : ℝ) • e τ + (c.2 : ℝ) • e (τ + π / 3) := by
  rw [site0, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3) τ]

theorem rot_site0_mem (τ : ℝ) (c : ℤ × ℤ) : rot τ (site0 c) ∈ latVec τ := mem_latVec.2 ⟨c.1, c.2, rot_site0 τ c⟩

theorem exists_site0 {τ : ℝ} {o p q : ℝ²} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) : ∃ c : ℤ × ℤ, q = p + rot τ (site0 c) := by
  obtain ⟨a, b, h⟩ := mem_latVec.1 (sub_mem_latVec hq hp)
  refine ⟨(a, b), ?_⟩
  rw [rot_site0, ← h]
  abel

theorem add_rot_one (τ : ℝ) (p v : ℝ²) : (p + rot τ v) 1 = p 1 + ht τ v := by rw [PiLp.add_apply, rot_one]

variable {ι : Type} {τ : ℝ} {W : ι → Tmpl}

/-- New points lie at positive depth. -/
theorem new_neg (h : ListValid τ W) {i : ι} {p a : ℝ²} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) : (p + rot τ a) 1 < 0 := by
  rw [add_rot_one]
  linarith [h.low i a ha, hp.2.1]

/-- **A new point and a kept site** have distance at least 1. -/
theorem new_far_kept (h : ListValid τ W) {i : ι} {p a q : ℝ²} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) (hq : q ∈ unitLattice τ 0) (hq0 : q 1 < 0)
    (hqo : q ∉ outPts τ W) : 1 ≤ dist (p + rot τ a) q := by
  by_contra hd
  rw [not_le] at hd
  obtain ⟨c, rfl⟩ := exists_site0 hp.1 hq
  rw [dist_add_left, dist_rot] at hd
  have hc : c ∉ (W i).Z := fun hc => hqo ⟨i, p, hp, c, hc, rfl⟩
  have h1 := h.high i a ha c hc hd
  rw [add_rot_one] at hq0
  linarith [hp.2.2]

/-- **Two new points** of different placements, or of one, have distance at least 1. -/
theorem new_far_new (h : ListValid τ W) {i j : ι} {p q a b : ℝ²} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) (hq : q ∈ anchors τ (W j)) (hb : b ∈ (W j).A)
    (hd : dist (p + rot τ a) (q + rot τ b) < 1) : i = j ∧ p = q ∧ a = b := by
  obtain ⟨c, hc⟩ := exists_site0 hp.1 hq.1
  have hd2 : dist (a - b) (site0 c) < 1 := by
    rw [hc, add_assoc, dist_add_left, ← rot_add, dist_rot, dist_eq_norm] at hd
    rw [dist_eq_norm]
    convert hd using 2
    abel
  by_cases h0 : i = j ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hs : site0 0 = 0 := by simp [site0]
    rw [hs, dist_zero_right, ← dist_eq_norm] at hd2
    have hr : rot τ (0 : ℝ²) = 0 := by simpa using rot_smul τ 0 (0 : ℝ²)
    rw [hs, hr, add_zero] at hc
    exact ⟨rfl, hc.symm, (h.sep i).eq_of_dist_lt ha hb hd2⟩
  · exfalso
    have h1 := h.apart i j c (fun hij hc0 => h0 ⟨hij, hc0⟩) a ha b hb hd2
    have h2 : q 1 = p 1 + ht τ (site0 c) := by rw [hc, add_rot_one]
    obtain ⟨-, hp1, hp2⟩ := hp
    obtain ⟨-, hq1, hq2⟩ := hq
    rcases h1 with h1 | h1 <;> linarith

/-- A bound for the depths at which the list changes the lattice. -/
def skin [Fintype ι] (W : ι → Tmpl) : ℝ := ∑ i, (|(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖)

theorem term_nonneg (t : Tmpl) : 0 ≤ |t.hi| + ∑ a ∈ t.A, ‖a‖ + ∑ z ∈ t.Z, ‖site0 z‖ := by positivity

theorem skin_nonneg [Fintype ι] (W : ι → Tmpl) : 0 ≤ skin W := Finset.sum_nonneg fun i _ => term_nonneg (W i)

theorem term_le_skin [Fintype ι] (W : ι → Tmpl) (i : ι) : |(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖ ≤ skin W :=
  Finset.single_le_sum (f := fun i => |(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖) (fun i _ => term_nonneg (W i)) (Finset.mem_univ i)

theorem hi_add_norm_le [Fintype ι] (W : ι → Tmpl) {i : ι} {a : ℝ²} (ha : a ∈ (W i).A) : (W i).hi + ‖a‖ ≤ skin W := by
  have h1 := term_le_skin W i
  have h2 := Finset.single_le_sum (f := fun a : ℝ² => ‖a‖) (fun a _ => norm_nonneg a) ha
  have h3 : 0 ≤ ∑ z ∈ (W i).Z, ‖site0 z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := le_abs_self (W i).hi
  linarith

theorem hi_add_norm_site_le [Fintype ι] (W : ι → Tmpl) {i : ι} {z : ℤ × ℤ} (hz : z ∈ (W i).Z) : (W i).hi + ‖site0 z‖ ≤ skin W := by
  have h1 := term_le_skin W i
  have h2 := Finset.single_le_sum (f := fun z : ℤ × ℤ => ‖site0 z‖) (fun z _ => norm_nonneg _) hz
  have h3 : 0 ≤ ∑ a ∈ (W i).A, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := le_abs_self (W i).hi
  linarith

theorem abs_coord_le (v : ℝ²) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v k
  rwa [Real.norm_eq_abs] at this

/-- Points `p + rot τ v` at an anchor `p` are at most `hi + |v|` deep. -/
theorem depth_le {t : Tmpl} {p : ℝ²} (hp : p ∈ anchors τ t) (v : ℝ²) : -(p + rot τ v) 1 ≤ t.hi + ‖v‖ := by
  have h1 := abs_coord_le (rot τ v) 1
  rw [norm_rot] at h1
  rw [PiLp.add_apply]
  linarith [hp.2.2, neg_abs_le ((rot τ v) 1)]

/-- **The set of a valid list is a wall.** -/
theorem listWall_isWall [Fintype ι] (h : ListValid τ W) : IsWallBelow (unitLattice τ 0) (listWall τ W) (skin W) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨hx, hx0, hxo⟩ | ⟨i, p, hp, a, ha, rfl⟩) y (⟨hy, hy0, hyo⟩ | ⟨j, q, hq, b, hb, rfl⟩) hne
    · exact sep_unitLattice τ 0 x hx y hy hne
    · rw [dist_comm]
      exact new_far_kept h hq hb hx hx0 hxo
    · exact new_far_kept h hp ha hy hy0 hyo
    · by_contra hd
      obtain ⟨-, rfl, rfl⟩ := new_far_new h hp ha hq hb (not_le.1 hd)
      exact hne rfl
  · rintro x (⟨-, hx0, -⟩ | ⟨i, p, hp, a, ha, rfl⟩)
    · exact hx0.le
    · exact (new_neg h hp ha).le
  · intro x hx
    constructor
    · rintro (⟨hx1, -, -⟩ | ⟨i, p, hp, a, ha, rfl⟩)
      · exact hx1
      · exact absurd (depth_le hp a) (by linarith [hi_add_norm_le W ha])
    · intro hxL
      refine Or.inl ⟨hxL, by linarith [skin_nonneg W], ?_⟩
      rintro ⟨i, p, hp, z, hz, rfl⟩
      linarith [depth_le hp (site0 z), hi_add_norm_site_le W hz]

end

end E99Hoop.ListWall
