module

public import E99Hoop.Exchange.MoveGeom
public import E99Hoop.Exchange.MoveTile
public import E99Hoop.Cut.Separate
public import E99Hoop.Poly.Round

@[expose] public section

/-!
# The kept points, slid along the rim and lowered (Lean push HEXCH, helper H)

`windowMove : WindowMove`: Lemma 5.5 of the text and 5.5 (a), (b), in a form without paths. The motion `G` lays the lattice `L₀` of the hull on the lattice of the cut; near the
window it is the shift by `-s t + 2 δ n` up to `2 ε`, `16 ε = δ²`. The kept points move by `v = s t - δ n`. A site `y` of `L₀` near a moved point has `G y` above the cut
(`Cut.Above.one_le_dist`). So `G` takes the bad area into (`Mv.bad_subset`)
* the part of the hull above the cut without the tiles of the low sites (up to a null set),
* the layer of the hull lifted by `3 δ` (`Mv.layer`),
* and four rectangles at the two ends of the column: two of width 3 and height `5 h R ρ`, two of width `S + 1` and small height near the rim.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

namespace Mv

/-- The numbers: `R` the radius, `E` the error of the disks, `S` the longest slide. -/
structure Num (R E ρ h δ S : ℝ) : Prop where
  hR : 0 < R
  hE : 0 ≤ E
  hρ : 0 < ρ
  hh : 0 < h
  hh8 : h ≤ 1 / 8
  hδ : 0 < δ
  hδ8 : δ ≤ 1 / 8
  hS : 0 ≤ S
  a : 300 * (S + 2) ^ 2 * E ≤ δ ^ 2 * R
  b : 8 * (S + 2) ^ 2 ≤ δ * R
  c : 100 * (S + 1) * (E + 1) ≤ h * (R * ρ)
  ρδ : ρ * (S + 1) ≤ δ / 8
  ρh : ρ * (S + 1) ≤ h / 8

section Numbers

variable {R E ρ h δ S : ℝ}

theorem Num.big (N : Num R E ρ h δ S) : 100 + 100 * S + 100 * E ≤ h * (R * ρ) := by
  have h1 := N.c
  have h2 := mul_nonneg N.hS N.hE
  linarith

theorem Num.hL (N : Num R E ρ h δ S) : h * (R * ρ) ≤ R * ρ / 8 := by
  have h1 := mul_le_mul_of_nonneg_right N.hh8 (mul_pos N.hR N.hρ).le
  linarith

theorem Num.ρ_le (N : Num R E ρ h δ S) : ρ ≤ 1 / 64 := by
  have h1 := N.ρδ
  have h2 := mul_nonneg N.hρ.le N.hS
  have h3 := N.hδ8
  linarith

theorem Num.LR (N : Num R E ρ h δ S) : R * ρ ≤ R / 64 := by
  have h1 := mul_le_mul_of_nonneg_left N.ρ_le N.hR.le
  linarith

/-- The two end rectangles near the rim are small. -/
theorem Num.ends (N : Num R E ρ h δ S) : (S + 1) * (2 * E + 2 + 2 * R * ρ ^ 2) ≤ h * (R * ρ) := by
  have h1 := N.c
  have h2 : R * ρ * (ρ * (S + 1)) ≤ R * ρ * (h / 8) := mul_le_mul_of_nonneg_left N.ρh (mul_pos N.hR N.hρ).le
  have h3 : 0 < h * (R * ρ) := mul_pos N.hh (mul_pos N.hR N.hρ)
  nlinarith

end Numbers

section Core

variable {A : Finset ℝ²} {o : ℝ²} {x ρ h κ δ S E ε : ℝ} {Q : Cut}

theorem wpos_eq (hQ : InWindow A o x ρ h κ Q) (z : ℝ²) : wpos A o x z = Q.ps z := by
  rw [wpos, ← hQ.z₀, ← hQ.φ]

theorem wlvl_eq (hQ : InWindow A o x ρ h κ Q) (z : ℝ²) : wlvl A o x z = Q.lv z := by
  rw [wlvl, ← hQ.z₀, ← hQ.φ]

theorem z₀_eq (hQ : InWindow A o x ρ h κ Q) : Q.z₀ = o + radius A • e (Q.φ + π / 2) := by
  rw [hQ.z₀, hQ.φ, sub_add_cancel]

theorem half_eq (hQ : InWindow A o x ρ h κ Q) : Q.ℓ / 2 = radius A * ρ * (1 / 2 - h) := by
  rw [hQ.ℓ]
  ring

theorem abs_ps_sub_le (z w : ℝ²) : |Q.ps z - Q.ps w| ≤ dist z w := by
  rw [Cut.ps, Cut.ps, pos_sub, dist_eq_norm]
  have h1 := abs_real_inner_le_norm (z - w) (e Q.φ)
  rwa [norm_e, mul_one] at h1

theorem dist_z₀_le (z : ℝ²) : dist z Q.z₀ ≤ |Q.ps z| + |Q.lv z| := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_pos_lvl Q.z₀ Q.φ, pos, pos, lvl, lvl, sub_self, inner_zero_left, inner_zero_left, sub_zero, sub_zero, add_sq, sq_abs, sq_abs]
  have h1 := mul_nonneg (abs_nonneg (Q.ps z)) (abs_nonneg (Q.lv z))
  have h2 : (inner ℝ (z - Q.z₀) (e Q.φ) : ℝ) = Q.ps z := rfl
  have h3 : (inner ℝ (z - Q.z₀) (e (Q.φ + π / 2)) : ℝ) = Q.lv z := rfl
  rw [h2, h3]
  linarith

theorem norm_smul_e (s α : ℝ) : ‖s • e α‖ = |s| := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]

/-- `shift_mem` in the window of the cut. -/
theorem shift (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {z u : ℝ²} (hz : z ∈ hull A) (hp : |Q.ps z| ≤ radius A * ρ) (hl : -(radius A / 2) ≤ Q.lv z)
    (hu0 : |inner ℝ u (e Q.φ)| ≤ S + 1) (hu1 : inner ℝ u (e (Q.φ + π / 2)) ≤ -(δ / 2)) (hu : ‖u‖ ≤ S + 2) : z + u ∈ interior (hull A) := by
  have h1 := N.big
  have h2 := N.hL
  have h3 := N.LR
  have h4 := N.hS
  have h5 := N.hE
  have h6 := N.hR
  rw [Cut.ps, z₀_eq hQ] at hp
  rw [Cut.lv, z₀_eq hQ] at hl
  exact shift_mem (φ := Q.φ) (convex_convexHull ℝ _) hin hout N.hS N.hδ N.ρδ N.hR N.hE N.a (by linarith) N.b hz hp hl hu0 hu1 hu

theorem lv_le (hQ : InWindow A o x ρ h κ Q) (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {z : ℝ²} (hz : z ∈ hull A) : Q.lv z ≤ E := by
  rw [Cut.lv, z₀_eq hQ]
  exact lvl_le (hout z hz)

/-- The coordinates of a point that is moved by `-s t + 2 δ n` up to `η`. -/
theorem coords {g z : ℝ²} {s η : ℝ} (hg : ‖g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ η) :
    |Q.ps g - Q.ps z + s| ≤ η ∧ |Q.lv g - Q.lv z - 2 * δ| ≤ η := by
  set r := g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) with hr
  have h1 := (abs_real_inner_le_norm r (e Q.φ)).trans (by rw [norm_e, mul_one])
  have h2 := (abs_real_inner_le_norm r (e (Q.φ + π / 2))).trans (by rw [norm_e, mul_one])
  have e1 : (inner ℝ r (e Q.φ) : ℝ) = Q.ps g - Q.ps z + s := by
    rw [Cut.ps, Cut.ps, pos_sub, hr, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp']
    ring
  have e2 : (inner ℝ r (e (Q.φ + π / 2)) : ℝ) = Q.lv g - Q.lv z - 2 * δ := by
    rw [Cut.lv, Cut.lv, lvl_sub, hr, inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp]
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1.trans hg, h2.trans hg⟩

/-- The way of the kept points. -/
def way (Q : Cut) (s δ : ℝ) : ℝ² := s • e Q.φ - δ • e (Q.φ + π / 2)

theorem way_ps (s δ : ℝ) : (inner ℝ (way Q s δ) (e Q.φ) : ℝ) = s := by
  rw [way, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp']
  ring

theorem way_lv (s δ : ℝ) : (inner ℝ (way Q s δ) (e (Q.φ + π / 2)) : ℝ) = -δ := by
  rw [way, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_e_self, inner_e_perp]
  ring

theorem norm_way_le {s : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) : ‖way Q s δ‖ ≤ s + δ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul_e, norm_smul_e, abs_of_nonneg hs, abs_of_nonneg hδ]

theorem kept_facts (hQ : InWindow A o x ρ h κ Q) (hκ1 : κ ≤ 1) (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) {p : ℝ²} (hp : p ∈ kept A Q) :
    p ∈ hull A ∧ |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p ∧ Q.c - 1 ≤ Q.lv p ∧ Q.lv p ≤ E := by
  classical
  rw [kept, Finset.mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : p ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 h1)
  refine ⟨h4, h2, h3, ?_, lv_le hQ hout h4⟩
  rcases h3 with h5 | ⟨a, -, h6, h7⟩
  · linarith
  · have h8 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p a)).1
    change -dist p a ≤ Q.lv p - Q.lv a at h8
    rw [hQ.σ] at h6
    linarith

/-- The rectangle over `[a, b]` between the levels `a'` and `b'`. -/
def box (Q : Cut) (a b a' b' : ℝ) : Set ℝ² := {z | (a ≤ Q.ps z ∧ Q.ps z ≤ b) ∧ a' ≤ Q.lv z ∧ Q.lv z ≤ b'}

theorem vol_box {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume (box Q a b a' b') = ENNReal.ofReal ((b' - a') * (b - a)) := rect_area Q.z₀ Q.φ h h'

theorem vol_box_real {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume.real (box Q a b a' b') = (b' - a') * (b - a) := by
  rw [measureReal_def, vol_box h h', ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]

theorem vol_box_ne_top {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') : volume (box Q a b a' b') ≠ ⊤ := by
  rw [vol_box h h']
  exact ENNReal.ofReal_ne_top

/-- The bad area of the kept points in their new places `K`. -/
def badK (A : Finset ℝ²) (Q : Cut) (θ : ℝ) (o₀ d : ℝ²) (K : Finset ℝ²) (h L : ℝ) : Set ℝ² :=
  {z | z ∈ hull A ∧ ∃ y ∈ unitLattice θ o₀, z - y ∈ dT θ d ∧ ((∃ p ∈ K, dist y p < 1) ∨ (y ∉ interior (hull A) ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ -(h / 4 * L) ≤ Q.lv z))}

/-- Where the motion takes the bad area. -/
def target (A : Finset ℝ²) (Q : Cut) (d : ℝ²) (δ h S L E m : ℝ) : Set ℝ² :=
  highD Q d ∪ (topPart A Q \ Q.lowD d) ∪ lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10) ∪
    (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L) ∪ box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L)) ∪
    (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-m) E ∪ box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-m) E)

/-- **Where the bad area goes.** -/
theorem bad_subset (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) (hε : δ ^ 2 = 16 * ε) (hκ0 : 0 ≤ κ) (hκε : κ ≤ ε) {θ s : ℝ} {o₀ d q y₀ : ℝ²} (hs0 : 0 ≤ s) (hsS : s ≤ S)
    (hmap : ∀ y ∈ unitLattice θ o₀, Blk.mo q (Q.θ - θ) y₀ y ∈ Q.lat)
    (hG : ∀ z, dist z Q.z₀ ≤ 3 * (radius A * ρ) → ‖Blk.mo q (Q.θ - θ) y₀ z - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ 2 * ε)
    {K : Finset ℝ²} (hK : ∀ p ∈ K, ∃ p₀ ∈ kept A Q, p = p₀ + way Q s δ) :
    badK A Q θ o₀ d K h (radius A * ρ) ⊆ Blk.mo q (Q.θ - θ) y₀ ⁻¹'
      target A Q (rot (Q.θ - θ) d) δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2) := by
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n4 := N.hS
  have n5 := N.hE
  have n6 := N.hR
  have n7 := N.hδ
  have n8 := N.hδ8
  have hεδ : ε ≤ δ / 128 := by nlinarith
  have hε1 : ε ≤ 1 / 1024 := by linarith
  have hε0 : 0 ≤ ε := hκ0.trans hκε
  have hhalf := half_eq hQ
  have hlo := hQ.lo
  have hhi := hQ.hi
  set R := radius A with hRdef
  set L := R * ρ with hLdef
  have hhL : Q.ℓ / 2 = L / 2 - h * L := by
    rw [hhalf]
    ring
  have hlo' : -(3 * (h * L)) ≤ Q.c := by linarith
  have hhi' : Q.c ≤ -(h * L / 2) := by linarith
  rintro z ⟨hz, y, hy, hzy, hcase⟩
  have hzy1 : dist z y ≤ 1 := by
    rw [dist_eq_norm]
    exact norm_le_of_mem_dT hzy
  have hzE := lv_le hQ hout hz
  rw [Set.mem_preimage]
  have hD := mo_mem_D Q (c := y₀) (q := q) hzy
  have hyL := hmap y hy
  have hGG : dist (Blk.mo q (Q.θ - θ) y₀ z) (Blk.mo q (Q.θ - θ) y₀ y) ≤ 1 := by
    rwa [dist_eq_norm, Blk.mo_sub, norm_rot, ← dist_eq_norm]
  have hGz := hG z
  have hGy := hG y
  set g := Blk.mo q (Q.θ - θ) y₀ z with hg
  set f := Blk.mo q (Q.θ - θ) y₀ y with hf
  -- what the two cases have in common
  have key : ∀ (_ : |Q.ps z| ≤ L) (_ : -(R / 2) ≤ Q.lv z) (_ : dist z Q.z₀ ≤ 3 * L) (_ : Q.c < Q.lv f) (_ : Q.c - 10 ≤ Q.lv g) (_ : |Q.ps g| ≤ L)
      (_ : g ∈ hull A → Q.ℓ / 2 < |Q.ps g| → g ∈ (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L) ∪
        box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L)) ∪ (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-(E + 1 + 2 * R * ρ ^ 2)) E ∪
        box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-(E + 1 + 2 * R * ρ ^ 2)) E)),
      g ∈ target A Q (rot (Q.θ - θ) d) δ h S L E (E + 1 + 2 * R * ρ ^ 2) := by
    intro k1 k2 k3 k4 k5 k6 k7
    by_cases hgH : g ∈ hull A
    · rcases lt_or_ge (Q.ℓ / 2) (|Q.ps g|) with h1 | h1
      · rcases k7 hgH h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2
      · by_cases h2 : g ∈ Q.lowD (rot (Q.θ - θ) d)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (show f ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨hyL, k4⟩) ⟨hD, h2⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hgH, h1, k5⟩, h2⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨hgH, ?_, k6, k5⟩))
      have h1 := hGz k3
      obtain ⟨h2, h3⟩ := coords h1
      rw [abs_le] at h2 h3
      have e1 : g - (3 * δ) • e (Q.φ + π / 2) = z + (g - z - (3 * δ) • e (Q.φ + π / 2)) := by abel
      rw [e1]
      refine interior_subset (shift hQ N hin hout hz k1 k2 ?_ ?_ ?_)
      · rw [inner_sub_left, real_inner_smul_left, inner_e_perp', mul_zero, sub_zero, ← pos_sub Q.z₀]
        change |Q.ps g - Q.ps z| ≤ _
        exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rw [inner_sub_left, real_inner_smul_left, inner_e_self, mul_one, ← lvl_sub Q.z₀]
        change Q.lv g - Q.lv z - 3 * δ ≤ _
        linarith [h3.2]
      · have e2 : g - z - (3 * δ) • e (Q.φ + π / 2) = (g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))) - (s • e Q.φ + δ • e (Q.φ + π / 2)) := by
          rw [show (3 * δ) • e (Q.φ + π / 2) = (2 * δ) • e (Q.φ + π / 2) + δ • e (Q.φ + π / 2) by rw [← add_smul]; congr 1; ring]
          abel
        rw [e2]
        have h4 := norm_sub_le (g - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))) (s • e Q.φ + δ • e (Q.φ + π / 2))
        have h5 := norm_add_le (s • e Q.φ) (δ • e (Q.φ + π / 2))
        rw [norm_smul_e, norm_smul_e, abs_of_nonneg hs0, abs_of_pos n7] at h5
        linarith
  rcases hcase with ⟨p, hp, hd⟩ | ⟨hyi, hps, hlv⟩
  · -- near a kept point
    obtain ⟨p₀, hp₀, rfl⟩ := hK p hp
    obtain ⟨c1, c2, c3, c4, c5⟩ := kept_facts hQ (by linarith) hout hp₀
    have hway := norm_way_le (Q := Q) hs0 n7.le
    have d1 : dist p₀ (p₀ + way Q s δ) ≤ S + 1 := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      linarith
    have d2 : dist z p₀ ≤ S + 3 := by
      have h1 := dist_triangle z y p₀
      have h2 := dist_triangle y (p₀ + way Q s δ) p₀
      rw [dist_comm (p₀ + way Q s δ) p₀] at h2
      linarith
    have d3 : dist p₀ Q.z₀ ≤ L := by
      have h1 := dist_z₀_le (Q := Q) p₀
      have h2 : |Q.lv p₀| ≤ 3 * (h * L) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have d4 : dist z Q.z₀ ≤ 3 * L := by
      have h1 := dist_triangle z p₀ Q.z₀
      linarith
    have d5 : dist y Q.z₀ ≤ 3 * L := by
      have h1 := dist_triangle y z Q.z₀
      have h2 := dist_triangle z p₀ Q.z₀
      rw [dist_comm y z] at h1
      linarith
    have c2' := abs_le.1 c2
    have hzp := abs_le.1 ((abs_ps_sub_le (Q := Q) z p₀).trans d2)
    have hzl := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ z p₀).trans d2)
    change -(S + 3) ≤ Q.lv z - Q.lv p₀ ∧ Q.lv z - Q.lv p₀ ≤ S + 3 at hzl
    have hfy : ‖f + way Q s δ - y - δ • e (Q.φ + π / 2)‖ ≤ 2 * ε := by
      have e1 : f + way Q s δ - y - δ • e (Q.φ + π / 2) = f - y - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) := by
        rw [way, two_mul, add_smul]
        abel
      rw [e1]
      exact hGy d5
    have hhigh : Q.c < Q.lv f := by
      by_contra hc
      rw [not_lt] at hc
      have h1 := c3.one_le_dist hyL hc n7.le (by linarith) hfy (room_five (by rw [hQ.σ]; exact hκ0) (by rw [hQ.σ]; exact hκε) hε1 hε)
      rw [dist_comm] at h1
      linarith
    have hgp : dist g p₀ ≤ 3 := by
      have e1 : g - p₀ = (g - f) + ((f + way Q s δ - y - δ • e (Q.φ + π / 2)) + ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2))) := by abel
      rw [dist_eq_norm, e1]
      have h1 := norm_add_le (g - f) ((f + way Q s δ - y - δ • e (Q.φ + π / 2)) + ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2)))
      have h2 := norm_add_le (f + way Q s δ - y - δ • e (Q.φ + π / 2)) ((y - (p₀ + way Q s δ)) + δ • e (Q.φ + π / 2))
      have h3 := norm_add_le (y - (p₀ + way Q s δ)) (δ • e (Q.φ + π / 2))
      rw [norm_smul_e, abs_of_pos n7, ← dist_eq_norm] at h3
      rw [← dist_eq_norm] at h1
      linarith
    have hgps := abs_le.1 ((abs_ps_sub_le (Q := Q) g p₀).trans hgp)
    have hglv := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ g p₀).trans hgp)
    change -3 ≤ Q.lv g - Q.lv p₀ ∧ Q.lv g - Q.lv p₀ ≤ 3 at hglv
    refine key (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) d4 hhigh (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) fun hgH hgl => Or.inl ?_
    have hgE := lv_le hQ hout hgH
    rcases lt_abs.1 hgl with h1 | h1
    · exact Or.inl ⟨⟨h1.le, by linarith⟩, by linarith, by linarith⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · -- near the rim
    have hps' := abs_le.1 hps
    have hlv' : -(h * L / 4) ≤ Q.lv z := by linarith
    have hpsL : |Q.ps z| ≤ L := hps.trans (by linarith)
    have d4 : dist z Q.z₀ ≤ 3 * L := by
      have h1 := dist_z₀_le (Q := Q) z
      have h2 : |Q.lv z| ≤ h * L := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨h2, h3⟩ := coords (hGz d4)
    rw [abs_le] at h2 h3
    have hgf := abs_le.1 ((abs_lvl_sub_le Q.z₀ Q.φ g f).trans hGG)
    change -1 ≤ Q.lv g - Q.lv f ∧ Q.lv g - Q.lv f ≤ 1 at hgf
    refine key hpsL (by linarith) d4 (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) fun hgH hgl => Or.inr ?_
    have hgE := lv_le hQ hout hgH
    have hzo : R - (E + 1) ≤ dist z o := by
      have h4 : R - E ≤ dist y o := by
        by_contra h5
        rw [not_le] at h5
        exact hyi (interior_mono hin (Metric.ball_subset_interior_closedBall (Metric.mem_ball.2 h5)))
      have h5 := dist_triangle y z o
      rw [dist_comm y z] at h5
      linarith
    have hzl : -(E + 1 + 2 * R * ρ ^ 2) ≤ Q.lv z := by
      have h4 : |pos (o + R • e (Q.φ + π / 2)) Q.φ z| ≤ R * ρ := by
        rw [← z₀_eq hQ]
        exact hpsL
      have h5 : -R ≤ lvl (o + R • e (Q.φ + π / 2)) Q.φ z := by
        rw [← z₀_eq hQ]
        change -R ≤ Q.lv z
        linarith
      have h6 := lvl_ge N.hρ.le (by linarith [N.ρ_le]) n6 (by linarith) hzo h4 h5
      rwa [← z₀_eq hQ] at h6
    rcases lt_abs.1 hgl with h1 | h1
    · exact Or.inl ⟨⟨h1.le, by linarith⟩, by linarith, hgE⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, hgE⟩

/-- **The area of the target.** -/
theorem vol_target (hQ : InWindow A o x ρ h κ Q) (N : Num (radius A) E ρ h δ S) (hin : Metric.closedBall o (radius A - E) ⊆ hull A)
    (hout : ∀ z ∈ hull A, dist z o ≤ radius A + E) (d : ℝ²) :
    volume (target A Q d δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2)) ≠ ⊤ ∧
      volume.real (target A Q d δ h S (radius A * ρ) E (E + 1 + 2 * radius A * ρ ^ 2)) ≤
        volume.real (topPart A Q \ Q.lowD d) + 40 * (h + δ) * (radius A * ρ) := by
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n4 := N.hS
  have n5 := N.hE
  have n6 := N.hR
  have n7 := N.hδ
  have n8 := N.hδ8
  have n9 := N.ends
  have hlo := hQ.lo
  set R := radius A with hRdef
  set L := R * ρ with hLdef
  have hm : 0 ≤ E + 1 + 2 * R * ρ ^ 2 := by positivity
  have hHc : IsCompact (hull A) := A.finite_toSet.isCompact_convexHull ℝ
  have hHf : volume (hull A) ≠ ⊤ := hHc.measure_ne_top
  have hlay : volume (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≤ ENNReal.ofReal (2 * L * (3 * δ)) := by
    refine layer hHc.isClosed.measurableSet hHf Q.z₀ Q.φ _ (by linarith) (by linarith) fun z hz h1 h2 => ?_
    rw [sub_eq_add_neg]
    refine interior_subset (shift hQ N hin hout hz h1 ?_ ?_ ?_ ?_)
    · change Q.c - 10 ≤ Q.lv z at h2
      linarith
    · rw [inner_neg_left, real_inner_smul_left, inner_e_perp', mul_zero, neg_zero, abs_zero]
      linarith
    · rw [inner_neg_left, real_inner_smul_left, inner_e_self, mul_one]
      linarith
    · rw [norm_neg, norm_smul_e, abs_of_pos (by linarith)]
      linarith
  have f0 : volume (highD Q d) ≠ ⊤ := by
    rw [volume_highD]
    exact ENNReal.zero_ne_top
  have f1 : volume (topPart A Q \ Q.lowD d) ≠ ⊤ := measure_ne_top_of_subset (fun z hz => hz.1.1) hHf
  have f2 : volume (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlay
  have v0 : volume.real (highD Q d) = 0 := by rw [measureReal_def, volume_highD, ENNReal.toReal_zero]
  have v2 : volume.real (lay (hull A) Q.z₀ Q.φ (3 * δ) L (Q.c - 10)) ≤ 2 * L * (3 * δ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlay
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))] at h1
  have b1 : Q.ℓ / 2 ≤ Q.ℓ / 2 + 3 := by linarith
  have b2 : -(Q.ℓ / 2 + 3) ≤ -(Q.ℓ / 2) := by linarith
  have b3 : -(4 * (h * L)) ≤ h * L := by linarith
  have b4 : Q.ℓ / 2 ≤ Q.ℓ / 2 + (S + 1) := by linarith
  have b5 : -(Q.ℓ / 2 + (S + 1)) ≤ -(Q.ℓ / 2) := by linarith
  have b6 : -(E + 1 + 2 * R * ρ ^ 2) ≤ E := by linarith
  have g3 := measureReal_union_le (μ := volume) (box Q (Q.ℓ / 2) (Q.ℓ / 2 + 3) (-(4 * (h * L))) (h * L)) (box Q (-(Q.ℓ / 2 + 3)) (-(Q.ℓ / 2)) (-(4 * (h * L))) (h * L))
  have g4 := measureReal_union_le (μ := volume) (box Q (Q.ℓ / 2) (Q.ℓ / 2 + (S + 1)) (-(E + 1 + 2 * R * ρ ^ 2)) E)
    (box Q (-(Q.ℓ / 2 + (S + 1))) (-(Q.ℓ / 2)) (-(E + 1 + 2 * R * ρ ^ 2)) E)
  rw [vol_box_real b1 b3, vol_box_real b2 b3] at g3
  rw [vol_box_real b4 b6, vol_box_real b5 b6] at g4
  have f3 := measure_union_ne_top (vol_box_ne_top (Q := Q) b1 b3) (vol_box_ne_top (Q := Q) b2 b3)
  have f4 := measure_union_ne_top (vol_box_ne_top (Q := Q) b4 b6) (vol_box_ne_top (Q := Q) b5 b6)
  refine ⟨measure_union_ne_top (measure_union_ne_top (measure_union_ne_top (measure_union_ne_top f0 f1) f2) f3) f4, ?_⟩
  rw [target]
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) v2)) g3)) g4).trans ?_
  rw [v0]
  have h1 : 0 ≤ δ * L := mul_nonneg n7.le (by linarith)
  linarith

end Core

/-- Long hoops: the numbers are as good as one likes. -/
theorem exists_long (a : ℝ) (ha : 0 ≤ a) : ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → 0 < D ∧ a * (11 / 10 * √D + 1) ≤ D / 2 := by
  refine ⟨max 1 ((5 * a) ^ 2), fun D hD => ?_⟩
  have h1 : 1 ≤ D := (le_max_left _ _).trans hD
  have h2 : 5 * a ≤ √D := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hD)
  have h3 : 1 ≤ √D := Real.one_le_sqrt.2 h1
  have h4 := Real.mul_self_sqrt (show 0 ≤ D by linarith)
  have h5 : 5 * a * √D ≤ √D * √D := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg D)
  have h6 : a * 1 ≤ a * √D := mul_le_mul_of_nonneg_left h3 ha
  exact ⟨by linarith, by linarith⟩

theorem exists_num {ρ h δ S : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hS : 0 ≤ S) (h1 : ρ * (S + 1) ≤ δ / 8)
    (h2 : ρ * (S + 1) ≤ h / 8) : ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → Num (D / 2) (11 / 10 * √D) ρ h δ S := by
  set a₁ := 300 * (S + 2) ^ 2 / δ ^ 2 with ha₁
  set a₂ := 8 * (S + 2) ^ 2 / δ with ha₂
  set a₃ := 100 * (S + 1) / (h * ρ) with ha₃
  have p₁ : 0 ≤ a₁ := by positivity
  have p₂ : 0 ≤ a₂ := by positivity
  have p₃ : 0 ≤ a₃ := by positivity
  obtain ⟨D₀, hD⟩ := exists_long (a₁ + a₂ + a₃) (by positivity)
  refine ⟨D₀, fun D hDD => ?_⟩
  obtain ⟨k0, k1⟩ := hD D hDD
  set E := 11 / 10 * √D with hE
  have hE0 : 0 ≤ E := by positivity
  have q₁ := mul_nonneg p₁ (show 0 ≤ E + 1 by linarith)
  have q₂ := mul_nonneg p₂ (show 0 ≤ E + 1 by linarith)
  have q₃ := mul_nonneg p₃ (show 0 ≤ E + 1 by linarith)
  have q₄ := mul_nonneg p₂ hE0
  have r₁ : a₁ * E ≤ D / 2 := by linarith
  have r₂ : a₂ ≤ D / 2 := by linarith
  have r₃ : a₃ * (E + 1) ≤ D / 2 := by linarith
  refine ⟨by linarith, hE0, hρ, hh, hh8, hδ, hδ8, hS, ?_, ?_, ?_, h1, h2⟩
  · have h3 : δ ^ 2 * (a₁ * E) = 300 * (S + 2) ^ 2 * E := by
      rw [ha₁]
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left r₁ (sq_nonneg δ)
  · have h3 : δ * a₂ = 8 * (S + 2) ^ 2 := by
      rw [ha₂]
      field_simp
    rw [← h3]
    exact mul_le_mul_of_nonneg_left r₂ hδ.le
  · have h3 : h * ρ * (a₃ * (E + 1)) = 100 * (S + 1) * (E + 1) := by
      rw [ha₃]
      field_simp
    rw [← h3, show h * (D / 2 * ρ) = h * ρ * (D / 2) by ring]
    exact mul_le_mul_of_nonneg_left r₃ (by positivity)

end Mv

open Mv

/-- **The kept points, slid along the rim and lowered by `δ`** (Lemma 5.5 of the text, and 5.5 (a), (b)). -/
theorem windowMove : WindowMove := by
  classical
  refine ⟨40, by norm_num, fun τ₀ h δ hτ hh hh8 hδ hδ8 => ?_⟩
  set ε := δ ^ 2 / 16 with hεdef
  have hε : 0 < ε := by positivity
  have hε16 : δ ^ 2 = 16 * ε := by
    rw [hεdef]
    ring
  obtain ⟨S, hS, η, hη, hslide⟩ := exists_slide hτ hε
  refine ⟨min η (ε / 4), by positivity, S, hS, min (δ / 8 / (S + 1)) (h / 8 / (S + 1)), by positivity, fun κ ρ hκ hκ₀ hρ hρ₀ => ?_⟩
  have hS1 : 0 < S + 1 := by linarith
  have h1 : ρ * (S + 1) ≤ δ / 8 := (le_div_iff₀ hS1).1 (hρ₀.trans (min_le_left _ _))
  have h2 : ρ * (S + 1) ≤ h / 8 := (le_div_iff₀ hS1).1 (hρ₀.trans (min_le_right _ _))
  obtain ⟨D₀, hD₀⟩ := exists_num hρ hh hh8 hδ hδ8 hS h1 h2
  refine ⟨D₀, fun A k v o hH hrd hD x Q hQ htilt θ o₀ d hθ _ => ?_⟩
  have N : Num (radius A) (11 / 10 * √(Metric.diam (A : Set ℝ²))) ρ h δ S := hD₀ _ hD
  set E := 11 / 10 * √(Metric.diam (A : Set ℝ²)) with hE
  have hin : Metric.closedBall o (radius A - E) ⊆ hull A := hrd.inside
  have hout : ∀ z ∈ hull A, dist z o ≤ radius A + E := hrd.outer
  have hκε : κ ≤ ε := by linarith [hκ₀.trans (min_le_right _ _)]
  have n1 := N.big
  have n2 := N.hL
  have n3 := N.LR
  have n5 := N.hE
  have hε1 : ε ≤ 1 / 1024 := by nlinarith
  -- the motion
  obtain ⟨l, hl, hl2⟩ := Slides.exists_near θ (o₀ - Q.z₀)
  set y₀ := o₀ + l with hy₀
  have hy₀L : unitLattice θ y₀ = unitLattice θ o₀ := unitLattice_eq_of_mem (add_mem_unitLattice (self_mem_unitLattice θ o₀) hl)
  have hy₀z : dist y₀ Q.z₀ ≤ 2 := by
    rwa [dist_eq_norm, hy₀, add_sub_right_comm]
  obtain ⟨s, hs0, hsS, q, hq, hqs⟩ := hslide Q (by
    rw [hQ.φ]
    exact htilt.trans (min_le_left _ _)) (y₀ + (2 * δ) • e (Q.φ + π / 2))
  have hmap : ∀ y ∈ unitLattice θ o₀, Blk.mo q (Q.θ - θ) y₀ y ∈ Q.lat := fun y hy => by
    rw [← hy₀L] at hy
    exact Blk.mo_mem hq hy
  have hG : ∀ z, dist z Q.z₀ ≤ 3 * (radius A * ρ) → ‖Blk.mo q (Q.θ - θ) y₀ z - z - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2))‖ ≤ 2 * ε := by
    intro z hz
    refine (norm_mo_sub_le _ _ _ _ _).trans ?_
    have h3 : q - y₀ - (-(s • e Q.φ) + (2 * δ) • e (Q.φ + π / 2)) = q - (y₀ + (2 * δ) • e (Q.φ + π / 2)) + s • e Q.φ := by abel
    rw [h3]
    have h4 : ‖z - y₀‖ ≤ 4 * (radius A * ρ) := by
      rw [← dist_eq_norm]
      have h5 := dist_triangle_right z y₀ Q.z₀
      linarith
    have h5 : |Q.θ - θ| * ‖z - y₀‖ ≤ |Q.θ - θ| * (4 * (radius A * ρ)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    rw [abs_sub_comm] at hθ
    linarith [hθ.trans (min_le_right _ _)]
  -- the points
  set K := (kept A Q).image fun p => p + way Q s δ with hKdef
  have hK : ∀ p ∈ K, ∃ p₀ ∈ kept A Q, p = p₀ + way Q s δ := fun p hp => by
    obtain ⟨p₀, h3, h4⟩ := Finset.mem_image.1 hp
    exact ⟨p₀, h3, h4.symm⟩
  have hsep : Sep (A : Set ℝ²) := fun p hp q hq => hH.sep p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq)
  obtain ⟨hTf, hTv⟩ := vol_target hQ N hin hout (rot (Q.θ - θ) d)
  have hsub := bad_subset (d := d) hQ N hin hout hε16 hκ.le hκε hs0 hsS hmap hG hK
  have hvol := measure_mono (μ := volume) hsub
  rw [Blk.vol_mo_preimage] at hvol
  have hhalf := half_eq hQ
  have hlo := hQ.lo
  have hway := norm_way_le (Q := Q) hs0 hδ.le
  refine ⟨K, badK A Q θ o₀ d K h (radius A * ρ), ?_, ?_, ?_, ?_, ne_top_of_le_ne_top hTf hvol, ?_, ?_, ?_⟩
  · intro p hp p' hp' hne
    obtain ⟨p₀, h3, rfl⟩ := hK p (Finset.mem_coe.1 hp)
    obtain ⟨p₁, h4, rfl⟩ := hK p' (Finset.mem_coe.1 hp')
    rw [dist_add_right]
    rw [kept, Finset.mem_filter] at h3 h4
    exact hsep p₀ (Finset.mem_coe.2 h3.1) p₁ (Finset.mem_coe.2 h4.1) fun h5 => hne (by rw [h5])
  · exact Finset.card_image_of_injective _ (add_left_injective _)
  · intro p hp
    obtain ⟨p₀, h3, rfl⟩ := hK p hp
    obtain ⟨c1, c2, -, c4, -⟩ := kept_facts hQ (by linarith) hout h3
    refine shift hQ N hin hout c1 (c2.trans (by rw [hhalf]; nlinarith)) (by linarith) ?_ ?_ (by linarith)
    · rw [way_ps, abs_of_nonneg hs0]
      linarith
    · rw [way_lv]
      linarith
  · intro p hp
    obtain ⟨p₀, h3, rfl⟩ := hK p hp
    obtain ⟨-, c2, -, c4, -⟩ := kept_facts hQ (by linarith) hout h3
    rw [wpos_eq hQ, wlvl_eq hQ, Cut.ps, Cut.lv, pos_add, lvl_add, way_ps, way_lv, ← hhalf]
    have c2' := abs_le.1 c2
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · exact fun z hz y hy hzy hp => ⟨hz, y, hy, hzy, Or.inl hp⟩
  · intro z hz y hy hzy hyi h3 h4
    rw [wpos_eq hQ, ← hhalf] at h3
    rw [wlvl_eq hQ] at h4
    exact ⟨hz, y, hy, hzy, Or.inr ⟨hyi, h3, h4⟩⟩
  · exact (ENNReal.toReal_mono hTf hvol).trans hTv

end

end Exchange

end E99Hoop
