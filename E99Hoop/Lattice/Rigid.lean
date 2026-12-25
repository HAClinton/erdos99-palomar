module

public import E99Hoop.Lattice.Rigid1

@[expose] public section

/-!
# One lattice on a clean disk: local rigidity (Lean push HD2, helper ha)

- `Site.tight`: in a clean disk of radius 50 with total excess `μ ≤ 1/20`, every triangle near the centre has the squares of its sides in `[1, 1 + 15μ]`.
- `Tr 𝒯 p q r ε`: some triangle of the triangulation has its corners, counterclockwise, within `ε` of `p`, `q`, `r`.
- `Tr.across`: from a triangle near a unit triangle to the triangle across a side, near the unit triangle across that side, with error `3ε + 15μ`.
- `walk`: walking from the triangle at the centre, every unit triangle of the lattice within 16 steps has a triangle of the triangulation near it.
- `locRigid : LocRigid`: **some unit lattice fits `Y` near `z` up to a constant times the local excess.** The constant is `6·10^18`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/-- The setting: a triangulation that is clean on the disk of radius 50 round `z`, with excess at most `μ ≤ 1/20` there. -/
structure Site (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z : ℝ²) (μ : ℝ) : Prop where
  del : IsDelaunay Y 𝒯
  clean : CleanOn 𝒯 (Metric.closedBall z 50)
  ex_le : exMeet 𝒯 (Metric.closedBall z 50) ≤ μ
  small : μ ≤ 1 / 20

theorem exMeet_nonneg {𝒯 : Finset (Finset ℝ²)} {U : Set ℝ²} (h : CleanOn 𝒯 U) : 0 ≤ exMeet 𝒯 U := by
  classical
  refine Finset.sum_nonneg fun T hT => ?_
  rw [Finset.mem_filter] at hT
  exact (h.1 T hT.1 hT.2).exF_nonneg

theorem exF_le_exMeet {𝒯 : Finset (Finset ℝ²)} {U : Set ℝ²} (h : CleanOn 𝒯 U) {T : Finset ℝ²} (hT : T ∈ 𝒯) (hU : (hull T ∩ U).Nonempty) :
    exF T ≤ exMeet 𝒯 U := by
  classical
  refine Finset.single_le_sum (f := exF) (fun S hS => ?_) (Finset.mem_filter.2 ⟨hT, hU⟩)
  rw [Finset.mem_filter] at hS
  exact (h.1 S hS.1 hS.2).exF_nonneg

namespace Site

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z : ℝ²} {μ : ℝ}

theorem nonneg (h : Site Y 𝒯 z μ) : 0 ≤ μ := (exMeet_nonneg h.clean).trans h.ex_le

theorem adm (h : Site Y 𝒯 z μ) {T : Finset ℝ²} (hT : T ∈ 𝒯) {t : ℝ²} (ht : t ∈ T) (hd : dist t z ≤ 50) : AdmissibleF T ∧ exF T ≤ μ := by
  have hU : (hull T ∩ Metric.closedBall z 50).Nonempty := ⟨t, subset_convexHull ℝ _ (Finset.mem_coe.2 ht), Metric.mem_closedBall.2 hd⟩
  exact ⟨h.clean.1 T hT hU, (exF_le_exMeet h.clean hT hU).trans h.ex_le⟩

theorem across (h : Site Y 𝒯 z μ) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c) (hd : dist a z ≤ 45) :
    ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  refine h.del.exists_across_of_cover hT h1 (left_mem_segment ℝ a b) fun x hx => ?_
  obtain ⟨y, hy, hyx⟩ := coverOfClean Y 𝒯 _ x h.del h.clean (Metric.mem_closedBall.2 (by linarith [dist_triangle x a z]))
  exact ⟨y, hy, by rwa [dist_comm]⟩

theorem acute (h : Site Y 𝒯 z μ) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c) (hd : dist a z ≤ 45) :
    0 < inner ℝ (a - c) (b - c) := by
  obtain ⟨T', hT', d, h2⟩ := h.across hT h1 hd
  obtain ⟨hA, he⟩ := h.adm hT h1.ha (by linarith)
  obtain ⟨hA', he'⟩ := h.adm hT' h2.hb (by linarith)
  exact not_obtuse h.del hT hT' h1 h2 hA hA' (he.trans h.small) (he'.trans h.small)

/-- **Triangles near the centre are nearly regular.** -/
theorem tight (h : Site Y 𝒯 z μ) {T : Finset ℝ²} (hT : T ∈ 𝒯) {a b c : ℝ²} (h1 : TriOf T a b c) (hd : dist a z ≤ 43) : Tight a b c μ := by
  obtain ⟨hA, he⟩ := h.adm hT h1.ha (by linarith)
  have hb : dist b z ≤ 45 := by linarith [dist_triangle b a z, hA.dist_le_two h1.hb h1.ha]
  have hc : dist c z ≤ 45 := by linarith [dist_triangle c a z, hA.dist_le_two h1.hc h1.ha]
  exact sides_of_acute h1 hA he h.small (h.acute hT h1 (by linarith)) (h.acute hT h1.rotate hb) (h.acute hT h1.rotate.rotate hc)

end Site

/-- Some triangle of `𝒯` has its corners, counterclockwise, within `ε` of `p`, `q`, `r`. -/
def Tr (𝒯 : Finset (Finset ℝ²)) (p q r : ℝ²) (ε : ℝ) : Prop :=
  ∃ T ∈ 𝒯, ∃ a b c, TriOf T a b c ∧ dist a p ≤ ε ∧ dist b q ≤ ε ∧ dist c r ≤ ε

namespace Tr

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z p q r s : ℝ²} {μ ε ε' : ℝ}

theorem rotate (h : Tr 𝒯 p q r ε) : Tr 𝒯 q r p ε := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨T, hT, b, c, a, h1.rotate, h3, h4, h2⟩

theorem mono (h : Tr 𝒯 p q r ε) (he : ε ≤ ε') : Tr 𝒯 p q r ε' := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  exact ⟨T, hT, a, b, c, h1, h2.trans he, h3.trans he, h4.trans he⟩

/-- **One step** across the side `p q`. -/
theorem across (h : Tr 𝒯 p q r ε) (hS : Site Y 𝒯 z μ) (hp : dist p z ≤ 39) (he : ε ≤ 1) (hs : tip q p = s) : Tr 𝒯 q p s (3 * ε + 15 * μ) := by
  obtain ⟨T, hT, a, b, c, h1, h2, h3, h4⟩ := h
  have ha : dist a z ≤ 40 := by linarith [dist_triangle a p z]
  have hb : dist b z ≤ 42 := by linarith [dist_triangle b a z, (hS.adm hT h1.ha (by linarith)).1.dist_le_two h1.hb h1.ha]
  obtain ⟨T', hT', d, h5⟩ := hS.across hT h1 (by linarith)
  have h6 := hS.tight hT' h5 (by linarith)
  have h0 := hS.nonneg
  have h7 : 0 ≤ ε := dist_nonneg.trans h2
  refine ⟨T', hT', b, a, d, h5, by linarith, by linarith, ?_⟩
  rw [← hs]
  exact apex_close h6 h0 h3 h2

end Tr

/-- The point with lattice coordinates `i`, `j`. -/
def Pt (θ : ℝ) (o : ℝ²) (i j : ℝ) : ℝ² := o + (i • e θ + j • e (θ + π / 3))

theorem tip_Pt (θ : ℝ) (o : ℝ²) (a b c d : ℝ) : tip (Pt θ o a b) (Pt θ o c d) = Pt θ o (a - (d - b)) (c - a + d) := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply ext2
  · simp only [tip, Pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_zero_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(d - b) * Real.cos θ / 4) * hs
  · simp only [tip, Pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, J_one_coord, e_zero_coord, e_one_coord, smul_eq_mul]
    rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(d - b) * Real.sin θ / 4) * hs

theorem tip_Pt_eq {θ : ℝ} {o : ℝ²} {a b c d i j : ℝ} (h1 : a - (d - b) = i) (h2 : c - a + d = j) :
    tip (Pt θ o a b) (Pt θ o c d) = Pt θ o i j := by
  rw [tip_Pt, h1, h2]

/-- A triangle near the upward unit triangle at `(i, j)`. -/
def Up (𝒯 : Finset (Finset ℝ²)) (θ : ℝ) (o : ℝ²) (i j ε : ℝ) : Prop := Tr 𝒯 (Pt θ o i j) (Pt θ o (i + 1) j) (Pt θ o i (j + 1)) ε

section Moves

variable {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z o : ℝ²} {μ θ i j ε : ℝ}

theorem dist_Pt_le (θ : ℝ) (o z : ℝ²) (a b : ℝ) : dist (Pt θ o a b) z ≤ |a| + |b| + dist o z := by
  have h1 := norm_add_le (a • e θ) (b • e (θ + π / 3))
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : dist (Pt θ o a b) o = ‖a • e θ + b • e (θ + π / 3)‖ := by rw [dist_eq_norm, Pt, add_sub_cancel_left]
  linarith [dist_triangle (Pt θ o a b) o z]

theorem near_Pt (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) {a b : ℝ} (ha : |a - i| ≤ 2) (hb : |b - j| ≤ 2) : dist (Pt θ o a b) z ≤ 39 := by
  have h1 := dist_Pt_le θ o z a b
  have h2 := abs_sub_abs_le_abs_sub a i
  have h3 := abs_sub_abs_le_abs_sub b j
  linarith

theorem Up.right (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o (i + 1) j (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate h).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i + 1 + 1) (j := j) (by ring) (by ring))
  exact h2.rotate.mono (by linarith)

theorem Up.left (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o (i - 1) j (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate (Tr.rotate h)).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i - 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i - 1) (j := j) (by ring) (by ring))
  have h3 := h2.rotate.rotate.mono (by linarith : 3 * (3 * ε + 15 * μ) + 15 * μ ≤ 9 * ε + 60 * μ)
  rw [Up, sub_add_cancel]
  exact h3

theorem Up.up (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o i (j + 1) (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := (Tr.rotate h).across hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j + 1) (by ring) (by ring))
  have h2 := h1.rotate.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i) (j := j + 1 + 1) (by ring) (by ring))
  exact h2.mono (by linarith)

theorem Up.down (h : Up 𝒯 θ o i j ε) (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2) (hij : |i| + |j| ≤ 16) (he : 3 * ε + 15 * μ ≤ 1) (h0 : 0 ≤ ε) :
    Up 𝒯 θ o i (j - 1) (9 * ε + 60 * μ) := by
  have hμ := hS.nonneg
  have h1 := Tr.across h hS (near_Pt ho hij (by simp) (by simp)) (by linarith)
    (tip_Pt_eq (i := i + 1) (j := j - 1) (by ring) (by ring))
  have h2 := h1.rotate.across hS (near_Pt ho hij (by simp) (by simp)) he (tip_Pt_eq (i := i) (j := j - 1) (by ring) (by ring))
  have h3 := h2.rotate.rotate.mono (by linarith : 3 * (3 * ε + 15 * μ) + 15 * μ ≤ 9 * ε + 60 * μ)
  rw [Up, sub_add_cancel]
  exact h3

end Moves

theorem abs_cast_natAbs (i : ℤ) : (i.natAbs : ℝ) = |(i : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- **The walk.** -/
theorem walk {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z o : ℝ²} {μ θ : ℝ} (hS : Site Y 𝒯 z μ) (ho : dist o z ≤ 2)
    (hμ : 60 * 10 ^ 16 * μ ≤ 1 / 10) (h0 : Up 𝒯 θ o 0 0 (60 * μ)) :
    ∀ n : ℕ, n ≤ 16 → ∀ i j : ℤ, i.natAbs + j.natAbs ≤ n → Up 𝒯 θ o i j (60 * 10 ^ n * μ) := by
  have hμ0 := hS.nonneg
  intro n
  induction n with
  | zero =>
    intro _ i j hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa using h0
  | succ n ih =>
    intro hn i j hij
    have ih' := ih (by omega)
    have p1 : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
    have p2 : (10 : ℝ) ^ n ≤ 10 ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have p3 : (10 : ℝ) ^ n * μ ≤ 10 ^ 15 * μ := mul_le_mul_of_nonneg_right p2 hμ0
    have p4 : 1 * μ ≤ 10 ^ n * μ := mul_le_mul_of_nonneg_right p1 hμ0
    have he : 3 * (60 * 10 ^ n * μ) + 15 * μ ≤ 1 := by linarith
    have he0 : 0 ≤ 60 * 10 ^ n * μ := by positivity
    have hstep : 9 * (60 * 10 ^ n * μ) + 60 * μ ≤ 60 * 10 ^ (n + 1) * μ := by
      rw [pow_succ]
      linarith
    have hb : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → |(a : ℝ)| + |(b : ℝ)| ≤ 16 := by
      intro a b hab
      rw [← abs_cast_natAbs, ← abs_cast_natAbs]
      exact_mod_cast (by omega : a.natAbs + b.natAbs ≤ 16)
    rcases lt_trichotomy i 0 with hi | hi | hi
    · have hk : (i + 1).natAbs + j.natAbs ≤ n := by omega
      have h1 := (ih' (i + 1) j hk).left hS ho (hb _ _ hk) he he0
      rw [Int.cast_add, Int.cast_one, add_sub_cancel_right] at h1
      exact Tr.mono h1 hstep
    · rcases lt_trichotomy j 0 with hj | hj | hj
      · have hk : i.natAbs + (j + 1).natAbs ≤ n := by omega
        have h1 := (ih' i (j + 1) hk).down hS ho (hb _ _ hk) he he0
        rw [Int.cast_add, Int.cast_one, add_sub_cancel_right] at h1
        exact Tr.mono h1 hstep
      · exact Tr.mono (ih' i j (by omega)) (by linarith)
      · have hk : i.natAbs + (j - 1).natAbs ≤ n := by omega
        have h1 := (ih' i (j - 1) hk).up hS ho (hb _ _ hk) he he0
        rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h1
        exact Tr.mono h1 hstep
    · have hk : (i - 1).natAbs + j.natAbs ≤ n := by omega
      have h1 := (ih' (i - 1) j hk).right hS ho (hb _ _ hk) he he0
      rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h1
      exact Tr.mono h1 hstep

/-- The start: the triangle at the centre fixes the lattice. -/
theorem start {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z : ℝ²} {μ : ℝ} (hS : Site Y 𝒯 z μ) :
    ∃ (θ : ℝ) (o : ℝ²), dist o z ≤ 2 ∧ Up 𝒯 θ o 0 0 (60 * μ) := by
  have hz : z ∈ Metric.closedBall z 50 := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (hS.clean.2 hz)
  obtain ⟨a, b, c, h1⟩ := hS.del.exists_triOf hT
  have hA := hS.clean.1 T hT ⟨z, hzT, hz⟩
  have ha : dist a z ≤ 2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 h1.ha)) hzT
  have ht := hS.tight hT h1 (by linarith)
  have hμ := hS.nonneg
  obtain ⟨d1, d2⟩ := ht.ab
  have hd0 : (0 : ℝ) ≤ dist a b := dist_nonneg
  have d3 : 1 ≤ dist a b := (one_le_sq_iff₀ hd0).1 d1
  have d4 : dist a b ≤ 1 + 15 * μ := by nlinarith
  have hn : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  have hn0 : ‖b - a‖ ≠ 0 := by rw [hn]; linarith
  obtain ⟨θ, -, hθ⟩ := exists_e_eq (v := ‖b - a‖⁻¹ • (b - a)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0])
  have hb : dist b (a + e θ) ≤ 15 * μ := by
    have e1 : b - (a + e θ) = (‖b - a‖ - 1) • e θ := by
      rw [sub_smul, one_smul, ← hθ, smul_smul, mul_inv_cancel₀ hn0, one_smul]
      abel
    rw [dist_eq_norm, e1, norm_smul, norm_e, mul_one, hn, Real.norm_of_nonneg (by linarith)]
    linarith
  have hc := apex_close ht hμ (a' := a) (by rw [dist_self]; positivity) hb
  rw [tip_add_e] at hc
  refine ⟨θ, a, ha, T, hT, a, b, c, h1, ?_, ?_, ?_⟩
  · simp [Pt, hμ]
  · simp only [Pt, zero_add, one_smul, zero_smul, add_zero]
    linarith
  · simp only [Pt, zero_add, one_smul, zero_smul]
    linarith

/-- **Local rigidity.** -/
theorem locRigid : LocRigid := by
  refine ⟨600 * 10 ^ 16, by norm_num, fun Y 𝒯 z hsep h hc => ?_⟩
  have hμ0 := exMeet_nonneg hc
  set μ := exMeet 𝒯 (Metric.closedBall z 50) with hμ
  by_cases hbig : 1 ≤ 600 * 10 ^ 16 * μ
  · refine ⟨0, 0, fun y _ _ => ?_, fun p _ hd => ?_⟩
    · obtain ⟨s, hs, hd⟩ := unitLattice_cover 0 0 y
      exact ⟨s, hs, hd.trans hbig⟩
    · obtain ⟨y, hy, hd'⟩ := coverOfClean Y 𝒯 _ p h hc (Metric.mem_closedBall.2 (by linarith))
      exact ⟨y, hy, by rw [dist_comm]; exact hd'.trans hbig⟩
  push Not at hbig
  have hS : Site Y 𝒯 z μ := ⟨h, hc, le_rfl, by linarith⟩
  obtain ⟨θ, o, ho, h0⟩ := start hS
  have hw := walk hS ho (by linarith) h0 16 le_rfl
  have key : ∀ s ∈ unitLattice θ o, dist s z ≤ 6 → ∃ y ∈ Y, dist y s ≤ 60 * 10 ^ 16 * μ := by
    rintro s ⟨i, j, rfl⟩ hd
    have h1 : ‖(i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3)‖ ≤ 8 := by
      have := dist_triangle_right (o + ((i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3))) o z
      rw [dist_eq_norm _ o, add_sub_cancel_left] at this
      linarith
    have h2 : (i : ℝ) ^ 2 + i * j + (j : ℝ) ^ 2 ≤ 64 := by
      rw [← norm_sq_lat θ]
      nlinarith [norm_nonneg ((i : ℝ) • e θ + (j : ℝ) • e (θ + π / 3))]
    have h3 : |(i : ℝ)| + |(j : ℝ)| ≤ 16 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      have h4 : -(|(i : ℝ)| * |(j : ℝ)|) ≤ i * j := by rw [← abs_mul]; exact neg_abs_le _
      nlinarith [sq_abs (i : ℝ), sq_abs (j : ℝ), sq_nonneg (|(i : ℝ)| - |(j : ℝ)|)]
    have h5 : i.natAbs + j.natAbs ≤ 16 := by
      rw [← abs_cast_natAbs, ← abs_cast_natAbs] at h3
      exact_mod_cast h3
    obtain ⟨T, hT, a, b, c, t1, t2, -, -⟩ := hw i j h5
    exact ⟨a, (h.triple T hT).1 t1.ha, t2⟩
  refine ⟨θ, o, fun y hy hd => ?_, fun p hp hd => ?_⟩
  · obtain ⟨s, hs, hd2⟩ := site_within θ o y
    have hd3 : dist y s ≤ 0.87 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    obtain ⟨y', hy', hd4⟩ := key s hs (by linarith [dist_triangle_left s z y])
    have e1 : y = y' := hsep.eq_of_dist_lt hy hy' (by linarith [dist_triangle_right y y' s])
    subst e1
    exact ⟨s, hs, by linarith⟩
  · obtain ⟨y, hy, hd2⟩ := key p hp (by linarith)
    exact ⟨y, hy, by rw [dist_comm]; linarith⟩

end

end E99Hoop.Lat
