module

public import E99Hoop.Cut.CountAbove

@[expose] public section

/-!
# The cut 3: areas of triangles that are close to lattice triangles (Lean push HCUT)

- `perturb_diff_le`, `perturb_diff_le'`: a triangle whose corners are within `σ ≤ 1/100` of those of a unit triangle of a lattice differs from it by an area of
  at most `288 σ`, on either side. A point of one that isn't in the other lies within `8 σ` of the line of a side.
- `volume_biUnion_le`: a finite union of sets of area at most `x`.
- `volume_near_le`: the points within 4 of a finite set `B` have area at most `51 |B|`.
- `IsDelaunay.card_le_two_mul`: a family of triangles with corners in `V` has at most `2 |V|` members.
- `GoodLevel.near'`: a point of `Y` within 12 of the line has a good partner or is within 2 of `B`.
- `GoodLevel.tri_near`: a triangle with a corner there is close to a lattice triangle, or that corner is within 2 of `B`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The line of a side, moved by `σ` at both ends, moves by little. -/
theorem ori_close {s s' p q z : ℝ²} {σ : ℝ} (hσ : σ ≤ 1 / 100) (h1 : dist s s' = 1) (hp : dist p s ≤ σ) (hq : dist q s' ≤ σ)
    (hz : dist z s ≤ 3) : |ori p q z - ori s s' z| ≤ 8 * σ := by
  have h0 : 0 ≤ σ := dist_nonneg.trans hp
  have e1 : ori p q z - ori s s' z = cross ((q - s') - (p - s)) (z - p) - cross (s' - s) (p - s) := by
    simp only [ori, cross, PiLp.sub_apply]
    ring
  rw [e1]
  have k1 : ‖(q - s') - (p - s)‖ ≤ 2 * σ := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  have k2 : ‖z - p‖ ≤ 3 + 1 / 100 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right z p s
    linarith
  have k3 : ‖s' - s‖ = 1 := by rw [← dist_eq_norm, dist_comm, h1]
  have k4 : ‖p - s‖ ≤ σ := by rwa [← dist_eq_norm]
  have k5 := abs_cross_le ((q - s') - (p - s)) (z - p)
  have k6 := abs_cross_le (s' - s) (p - s)
  have k7 : ‖(q - s') - (p - s)‖ * ‖z - p‖ ≤ 2 * σ * (3 + 1 / 100) := mul_le_mul k1 k2 (norm_nonneg _) (by linarith)
  rw [k3, one_mul] at k6
  have k8 := abs_sub (cross ((q - s') - (p - s)) (z - p)) (cross (s' - s) (p - s))
  linarith

/-- The strip along a unit side. -/
def sideStrip (s : ℝ²) (φ σ : ℝ) : Set ℝ² := {z | (-3 ≤ pos s φ z ∧ pos s φ z ≤ 3) ∧ -(8 * σ) ≤ lvl s φ z ∧ lvl s φ z ≤ 8 * σ}

theorem volume_sideStrip (s : ℝ²) (φ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : volume (sideStrip s φ σ) = ENNReal.ofReal (96 * σ) := by
  rw [sideStrip, rect_area _ _ (by norm_num) (by linarith)]
  congr 1
  ring

theorem lvl_self_eq (s : ℝ²) (φ : ℝ) (z : ℝ²) : lvl s φ z = ori s (s + e φ) z := by
  rw [lvl, ori, add_sub_cancel_left, ← J_e, real_inner_comm, inner_J_left]

/-- A point on different sides of the two lines lies in the strip. -/
theorem mem_sideStrip {s p q z : ℝ²} {φ σ : ℝ} (hσ : σ ≤ 1 / 100) (hp : dist p s ≤ σ) (hq : dist q (s + e φ) ≤ σ) (hz : dist z s ≤ 3)
    (h : (0 ≤ ori s (s + e φ) z ∧ ori p q z < 0) ∨ (ori s (s + e φ) z < 0 ∧ 0 ≤ ori p q z)) : z ∈ sideStrip s φ σ := by
  have h1 := abs_le.1 (ori_close hσ (by rw [dist_self_add_right, norm_e]) hp hq hz)
  have h2 := abs_le.1 ((abs_pos_sub_le s φ z s).trans hz)
  have h3 : pos s φ s = 0 := by rw [pos, sub_self, inner_zero_left]
  rw [h3, sub_zero] at h2
  refine ⟨h2, ?_⟩
  rw [lvl_self_eq]
  rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
  · exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

theorem nbr_succ_eq (θ : ℝ) (a : ℝ²) (k : ℕ) : nbr θ a (k + 1) = nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3)) := by
  rw [nbr, nbr, e_step]
  abel

theorem nbr_back (θ : ℝ) (a : ℝ²) (k : ℕ) : a = nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3)) := by
  rw [nbr, e_opp]
  abel

/-- The three strips round the unit triangle. -/
def triStrips (θ : ℝ) (a : ℝ²) (k : ℕ) (σ : ℝ) : Set ℝ² :=
  sideStrip a (θ + k * (π / 3)) σ ∪ (sideStrip (nbr θ a k) (θ + (k + 2 : ℕ) * (π / 3)) σ ∪
    sideStrip (nbr θ a (k + 1)) (θ + (k + 1 + 3 : ℕ) * (π / 3)) σ)

theorem volume_triStrips (θ : ℝ) (a : ℝ²) (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : volume (triStrips θ a k σ) ≤ ENNReal.ofReal (288 * σ) := by
  refine (measure_union_le _ _).trans ((add_le_add_right (measure_union_le _ _) _).trans ?_)
  rw [volume_sideStrip _ _ hσ, volume_sideStrip _ _ hσ, volume_sideStrip _ _ hσ, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Both differences lie in the strips.** -/
theorem diff_subset_strips {θ σ : ℝ} {a p q r : ℝ²} {k : ℕ} (hσ : σ ≤ 1 / 100) (hp : dist p a ≤ σ) (hq : dist q (nbr θ a k) ≤ σ)
    (hr : dist r (nbr θ a (k + 1)) ≤ σ) (ho : 0 < ori p q r) :
    utri θ a k \ convexHull ℝ {p, q, r} ⊆ triStrips θ a k σ ∧ convexHull ℝ {p, q, r} \ utri θ a k ⊆ triStrips θ a k σ := by
  have n1 := dist_nbr θ a k
  have n2 := dist_nbr θ a (k + 1)
  have hq' : dist q (a + e (θ + k * (π / 3))) ≤ σ := hq
  have hr' : dist r (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) ≤ σ := by rwa [← nbr_succ_eq]
  have hp' : dist p (nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3))) ≤ σ := by rwa [← nbr_back]
  have hutri : ∀ z, z ∈ utri θ a k ↔ 0 ≤ ori a (a + e (θ + k * (π / 3))) z ∧
      0 ≤ ori (nbr θ a k) (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) z ∧
      0 ≤ ori (nbr θ a (k + 1)) (nbr θ a (k + 1) + e (θ + (k + 1 + 3 : ℕ) * (π / 3))) z := by
    intro z
    rw [utri, mem_convexHull_tri (ori_utri_pos θ a k), ← nbr_succ_eq, ← nbr_back]
    rfl
  have far : ∀ z, dist z a ≤ 1 + 1 / 100 → dist z a ≤ 3 ∧ dist z (nbr θ a k) ≤ 3 ∧ dist z (nbr θ a (k + 1)) ≤ 3 := by
    intro z hz
    have t1 := dist_triangle_right z (nbr θ a k) a
    have t2 := dist_triangle_right z (nbr θ a (k + 1)) a
    exact ⟨by linarith, by linarith, by linarith⟩
  constructor
  · rintro z ⟨hz, hn⟩
    obtain ⟨f1, f2, f3⟩ := far z (by linarith [dist_le_of_mem_utri hz])
    obtain ⟨u1, u2, u3⟩ := (hutri z).1 hz
    rw [mem_convexHull_tri ho] at hn
    by_cases c1 : 0 ≤ ori p q z
    · by_cases c2 : 0 ≤ ori q r z
      · have c3 : ori r p z < 0 := not_le.1 fun c3 => hn ⟨c1, c2, c3⟩
        exact Or.inr (Or.inr (mem_sideStrip hσ hr hp' f3 (Or.inl ⟨u3, c3⟩)))
      · exact Or.inr (Or.inl (mem_sideStrip hσ hq hr' f2 (Or.inl ⟨u2, not_le.1 c2⟩)))
    · exact Or.inl (mem_sideStrip hσ hp hq' f1 (Or.inl ⟨u1, not_le.1 c1⟩))
  · rintro z ⟨hz, hn⟩
    have hball : convexHull ℝ {p, q, r} ⊆ Metric.closedBall a (1 + 1 / 100) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro x (rfl | rfl | rfl)
      · exact Metric.mem_closedBall.2 (by linarith)
      · exact Metric.mem_closedBall.2 (by linarith [dist_triangle x (nbr θ a k) a])
      · exact Metric.mem_closedBall.2 (by linarith [dist_triangle x (nbr θ a (k + 1)) a])
    obtain ⟨f1, f2, f3⟩ := far z (Metric.mem_closedBall.1 (hball hz))
    obtain ⟨u1, u2, u3⟩ := (mem_convexHull_tri ho).1 hz
    rw [hutri] at hn
    by_cases c1 : 0 ≤ ori a (a + e (θ + k * (π / 3))) z
    · by_cases c2 : 0 ≤ ori (nbr θ a k) (nbr θ a k + e (θ + (k + 2 : ℕ) * (π / 3))) z
      · have c3 := not_le.1 fun c3 => hn ⟨c1, c2, c3⟩
        exact Or.inr (Or.inr (mem_sideStrip hσ hr hp' f3 (Or.inr ⟨c3, u3⟩)))
      · exact Or.inr (Or.inl (mem_sideStrip hσ hq hr' f2 (Or.inr ⟨not_le.1 c2, u2⟩)))
    · exact Or.inl (mem_sideStrip hσ hp hq' f1 (Or.inr ⟨not_le.1 c1, u1⟩))

theorem TriOf.hull_eq {T : Finset ℝ²} {p q r : ℝ²} (h : TriOf T p q r) : hull T = convexHull ℝ {p, q, r} := by rw [hull, h.1]

/-- **The part of a triangle outside the lattice triangle.** -/
theorem perturb_diff_le {T : Finset ℝ²} {θ σ : ℝ} {a p q r : ℝ²} {k : ℕ} (hσ : σ ≤ 1 / 100) (hT : TriOf T p q r) (hp : dist p a ≤ σ)
    (hq : dist q (nbr θ a k) ≤ σ) (hr : dist r (nbr θ a (k + 1)) ≤ σ) : volume (hull T \ utri θ a k) ≤ ENNReal.ofReal (288 * σ) := by
  rw [hT.hull_eq]
  exact (measure_mono (diff_subset_strips hσ hp hq hr hT.2).2).trans (volume_triStrips θ a k (dist_nonneg.trans hp))

/-- **The part of the lattice triangle outside the triangle.** -/
theorem perturb_diff_le' {T : Finset ℝ²} {θ σ : ℝ} {a p q r : ℝ²} {k : ℕ} (hσ : σ ≤ 1 / 100) (hT : TriOf T p q r) (hp : dist p a ≤ σ)
    (hq : dist q (nbr θ a k) ≤ σ) (hr : dist r (nbr θ a (k + 1)) ≤ σ) : volume (utri θ a k \ hull T) ≤ ENNReal.ofReal (288 * σ) := by
  rw [hT.hull_eq]
  exact (measure_mono (diff_subset_strips hσ hp hq hr hT.2).1).trans (volume_triStrips θ a k (dist_nonneg.trans hp))

theorem volume_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℝ²) {x : ℝ} (_ : 0 ≤ x)
    (h : ∀ i ∈ s, volume (f i) ≤ ENNReal.ofReal x) : volume (⋃ i ∈ s, f i) ≤ ENNReal.ofReal (s.card * x) := by
  refine (measure_biUnion_finset_le s f).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

theorem volume_near_le (B : Finset ℝ²) : volume {z : ℝ² | ∃ b ∈ B, dist z b ≤ 4} ≤ ENNReal.ofReal (B.card * 51) := by
  have h1 : {z : ℝ² | ∃ b ∈ B, dist z b ≤ 4} = ⋃ b ∈ B, Metric.closedBall b 4 := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Metric.mem_closedBall]
  rw [h1]
  refine volume_biUnion_le B _ (by norm_num) fun b _ => ?_
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_d2])

/-- A family of triangles with corners in `V` has at most `2 |V|` members. -/
theorem IsDelaunay.card_le_two_mul {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {V : Finset ℝ²}
    (hV : ∀ T ∈ 𝒮, ∀ t ∈ T, t ∈ V) : (𝒮.card : ℝ) ≤ 2 * V.card := by
  obtain ⟨d, -, hd⟩ := exists_genDir Y isOpen_univ Set.univ_nonempty
  have h1 := h.card_le_local h𝒮 hd (V := V) (W₁ := ∅) (W₂ := ∅) (fun T hT v hv => Or.inl (hV T hT v hv.mem))
    (fun T hT v hv => Or.inl (hV T hT v hv.mem))
  simp only [Finset.card_empty, add_zero] at h1
  exact_mod_cast h1

namespace Cut

variable {Q : Cut} {Y B : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

/-- `GoodLevel.near` with the widest margin the good level allows. -/
theorem GoodLevel.near' (h : Q.GoodLevel Y 𝒯 B) {y : ℝ²} (hy : y ∈ Y) (h1 : |Q.lv y - Q.c| ≤ 12) (h2 : |Q.ps y| ≤ Q.ℓ / 2 + 3) :
    (∃ a, Q.Good Y 𝒯 a ∧ dist y a ≤ Q.σ) ∨ ∃ b ∈ B, dist y b ≤ 2 := by
  have key : ∀ x ∈ Q.lat, dist y x ≤ 1 → x ∉ B → Q.Good Y 𝒯 x := by
    intro x hx hd hB
    have k1 := abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ x y)
    have k2 := abs_ps_le (Q := Q) x y
    rw [dist_comm] at k1 k2
    have k3 := abs_le.1 h1
    refine h.good x hx (abs_le.2 ?_) (by linarith) hB
    constructor
    · linarith [k1.1, k3.1]
    · linarith [k1.2, k3.2]
  obtain ⟨s, hs, hd⟩ := unitLattice_cover Q.θ Q.o y
  by_cases hsB : s ∈ B
  · exact Or.inr ⟨s, hsB, by linarith⟩
  have hgs := key s hs hd hsB
  obtain ⟨x, hx, hdx⟩ := hgs.mat.site y hy (by linarith)
  rw [unitLattice_eq_of_mem hgs.site] at hx
  have hσ := h.σ1
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨x, hxB, by linarith⟩
  · exact Or.inl ⟨x, key x hx (by linarith) hxB, hdx⟩

/-- `T` is close to the lattice triangle `a, nbr k, nbr (k + 1)`, corner by corner. -/
def Close (Q : Cut) (T : Finset ℝ²) (a : ℝ²) (k : ℕ) : Prop :=
  a ∈ Q.lat ∧ ∃ p q r, TriOf T p q r ∧ dist p a ≤ Q.σ ∧ dist q (nbr Q.θ a k) ≤ Q.σ ∧ dist r (nbr Q.θ a (k + 1)) ≤ Q.σ

/-- **Triangles near the line** are close to lattice triangles, or near `B`. -/
theorem GoodLevel.tri_near (h : Q.GoodLevel Y 𝒯 B) {T : Finset ℝ²} (hT : T ∈ 𝒯) {t : ℝ²} (ht : t ∈ T) (h1 : |Q.lv t - Q.c| ≤ 12)
    (h2 : |Q.ps t| ≤ Q.ℓ / 2 + 3) : (∃ a k, Q.Close T a k) ∨ ∃ b ∈ B, dist t b ≤ 2 := by
  rcases h.near' ((h.del.triple T hT).1 ht) h1 h2 with ⟨a, ha, hd⟩ | hb
  · obtain ⟨-, k, -, p, q, h3, h4, h5⟩ := ha.tri h.del hd hT ht
    exact Or.inl ⟨a, k, ha.site, t, p, q, h3, hd, h4, h5⟩
  · exact Or.inr hb

/-- The corners of a triangle close to a lattice triangle are above exactly if those of the lattice triangle have level more than `c`. -/
theorem Close.above {T : Finset ℝ²} {a : ℝ²} {k : ℕ} (h : Q.Close T a k) (hσ : Q.σ ≤ 1 / 100) :
    (∃ t ∈ T, Q.Above t) ↔ ¬ (Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c) := by
  obtain ⟨ha, p, q, r, hT, h1, h2, h3⟩ := h
  have k1 := above_iff hσ ha h1
  have k2 := above_iff hσ (lat_nbr ha k) h2
  have k3 := above_iff hσ (lat_nbr ha (k + 1)) h3
  constructor
  · rintro ⟨t, ht, hA⟩ ⟨l1, l2, l3⟩
    rcases hT.mem_iff.1 ht with rfl | rfl | rfl
    · exact absurd (k1.1 hA) (not_lt.2 l1)
    · exact absurd (k2.1 hA) (not_lt.2 l2)
    · exact absurd (k3.1 hA) (not_lt.2 l3)
  · intro hn
    by_contra hcon
    push Not at hcon
    exact hn ⟨not_lt.1 fun hlt => hcon p hT.ha (k1.2 hlt), not_lt.1 fun hlt => hcon q hT.hb (k2.2 hlt),
      not_lt.1 fun hlt => hcon r hT.hc (k3.2 hlt)⟩

theorem Close.diff_le {T : Finset ℝ²} {a : ℝ²} {k : ℕ} (h : Q.Close T a k) (hσ : Q.σ ≤ 1 / 100) :
    volume (hull T \ utri Q.θ a k) ≤ ENNReal.ofReal (288 * Q.σ) := by
  obtain ⟨-, p, q, r, hT, h1, h2, h3⟩ := h
  exact perturb_diff_le hσ hT h1 h2 h3

end Cut

end

end E99Hoop
