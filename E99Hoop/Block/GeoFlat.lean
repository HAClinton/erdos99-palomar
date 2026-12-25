module

public import E99Hoop.Block.GeoSide

@[expose] public section

/-!
# Short stretches of the rim are flat (Lean push HBLK, helper A)

* `Ge.corner_line`: seen from the corner `l` of the run, in the frame `α l + 180°`, the corner `j` of the run lies within `(K₁ / √D) |j - l|` of the point at the position `l - j` on the axis.
* `Ge.count_corners`: `2 s + 1` corners of the run round the corner `l` are on the frontier of the hull, at positions at most `s`.
* `flatRim : FlatRim`, with the constant `K₁ + 1`; `z₀` is the corner nearest to the position `x √D`, `φ'` is the direction of its side, turned by 180°.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ge

/-- A point between two points of a convex set on its sides, both not under it, and a third one under it. -/
theorem under_chord {K : Set ℝ²} (hK : Convex ℝ K) {z₀ p q y z : ℝ²} {φ X Y : ℝ} (hp : p ∈ K) (hq : q ∈ K) (hy : y ∈ K) (p1 : pos z₀ φ p ≤ -X) (q1 : X ≤ pos z₀ φ q)
    (p2 : -Y ≤ lvl z₀ φ p) (q2 : -Y ≤ lvl z₀ φ q) (y1 : pos z₀ φ y = pos z₀ φ z) (y2 : lvl z₀ φ y ≤ lvl z₀ φ z) (z1 : |pos z₀ φ z| ≤ X) (z2 : lvl z₀ φ z ≤ -Y) : z ∈ K := by
  have z3 := abs_le.1 z1
  obtain ⟨s, s0, s1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ) (x := pos z₀ φ z) hK hp hq (p1.trans z3.1) (z3.2.trans q1)
  refine Rim.mem_of_between hK hy hs y1 hsx y2 (z2.trans ?_)
  rw [Rim.lvl_comb]
  have k1 := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ 1 - s)
  have k2 := mul_le_mul_of_nonneg_left q2 s0
  linarith

/-- A deep point in a frame near `φ`, seen in the frame `φ`. -/
theorem deep_lvl {o z₀ : ℝ²} {φ φ' κ P Q : ℝ} (h : ‖e φ' - e φ‖ ≤ κ) (hQ : 0 ≤ Q) :
    lvl o φ (Price.pt z₀ φ' P (-Q)) ≤ lvl o φ z₀ + κ * |P| - Q * (1 - κ) := by
  have h1 := lvl_sub o φ (Price.pt z₀ φ' P (-Q)) z₀
  rw [Price.pt, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e (φ' + π / 2), add_sub_add_right_eq_sub, ← inner_e_e,
    real_inner_comm (e (φ + π / 2)), real_inner_comm (e φ)] at h1
  have h2 := inner_near h (φ + π / 2)
  have h3 := (abs_le.1 (inner_near h φ)).1
  rw [add_sub_cancel_left, Real.cos_pi_div_two, sub_zero] at h2
  rw [sub_self, Real.cos_zero] at h3
  have h4 : P * inner ℝ (e (φ + π / 2)) (e φ') ≤ κ * |P| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left (by linarith : 1 - κ ≤ (inner ℝ (e φ) (e φ') : ℝ)) hQ
  rw [Price.pt]
  linarith

theorem dist_pt_le (z₀ : ℝ²) (φ P Q : ℝ) : dist (Price.pt z₀ φ P Q) z₀ ≤ |P| + |Q| := by
  rw [dist_eq_norm, Price.pt, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_e, norm_e, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

variable (S : Runs)

/-- **The corners of the run seen from one of them.** -/
theorem corner_line {n : ℕ} (ht : ∀ j l : ℤ, S.a n ≤ j → j < S.a n + S.N n → S.a n ≤ l → l < S.a n + S.N n → |(S.H n).α j - (S.H n).α l| ≤ K₁ S / S.R n)
    {l j : ℤ} (l1 : S.a n ≤ l) (l2 : l < S.a n + S.N n) (j1 : S.a n ≤ j) (j2 : j ≤ S.a n + S.N n) :
    ‖(S.H n).c j - (S.H n).c l - ((l : ℝ) - j) • e ((S.H n).α l + π)‖ ≤ K₁ S / S.R n * |(j : ℝ) - l| := by
  have h1 := chain_abs (f := (S.H n).c) (u := e ((S.H n).α l)) (κ := K₁ S / S.R n) (p := l) (q := j) fun i hi => by
    rw [(S.H n).c_step]
    exact (dist_e_le _ _).trans (ht i l (by omega) (by omega) l1 l2)
  have h2 : ((l : ℝ) - j) • e ((S.H n).α l + π) = ((j : ℝ) - l) • e ((S.H n).α l) := by
    rw [e_add_pi]
    module
  rwa [h2]

theorem corner_dist {A : Finset ℝ²} (H : Rim.RimData A) (l j : ℤ) : dist (H.c j) (H.c l) ≤ |(j : ℝ) - l| := by
  have h1 := chain_abs (f := H.c) (u := 0) (κ := 1) (p := l) (q := j) fun i _ => by rw [H.c_step, sub_zero, norm_e]
  rwa [smul_zero, sub_zero, one_mul, ← dist_eq_norm] at h1

theorem c_injOn {n : ℕ} (h : (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π) : Set.InjOn (S.H n).c (Set.Icc (S.a n) (S.a n + S.N n)) := by
  intro i hi j hj hij
  have h1 := (S.H n).c_polar i
  have h2 := (S.H n).c_polar j
  rw [← hij] at h2
  replace h2 := h1.symm.trans h2
  have h3 : 0 < ‖(S.H n).c i - (S.H n).o‖ := by
    have h4 := ((S.H n).radius_bounds i).1
    change (S.H n).D / 2 - 11 / 10 * S.R n ≤ _ at h4
    rw [← R_sq S n] at h4
    have := R_ge S n
    nlinarith
  have hm := (S.H n).φ_mono.monotone
  have m1 := hm hi.1
  have m2 := hm hi.2
  have m3 := hm hj.1
  have m4 := hm hj.2
  refine (S.H n).φ_mono.injective (eq_of_e_eq (smul_right_injective _ h3.ne' h2) ?_)
  rw [abs_lt]
  constructor <;> linarith [Real.pi_pos]

/-- **Many corners on a short stretch.** -/
theorem count_corners {n : ℕ} (h : (S.H n).φ (S.a n + S.N n) < (S.H n).φ (S.a n) + π) {l : ℤ} {s : ℕ} (l1 : S.a n ≤ l - s) (l2 : l + s ≤ S.a n + S.N n) {φ' X Y : ℝ}
    (hs : (s : ℝ) ≤ X) (hY : ∀ j : ℤ, l - s ≤ j → j ≤ l + s → -Y ≤ lvl ((S.H n).c l) φ' ((S.H n).c j)) :
    2 * s + 1 ≤ {q ∈ (S.A n : Set ℝ²) | |pos ((S.H n).c l) φ' q| ≤ X ∧ q ∈ frontier (hull (S.A n)) ∧ -Y ≤ lvl ((S.H n).c l) φ' q}.ncard := by
  classical
  have h1 : (((Finset.Icc (l - s) (l + s)).image (S.H n).c : Finset ℝ²) : Set ℝ²) ⊆
      {q ∈ (S.A n : Set ℝ²) | |pos ((S.H n).c l) φ' q| ≤ X ∧ q ∈ frontier (hull (S.A n)) ∧ -Y ≤ lvl ((S.H n).c l) φ' q} := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    rw [Finset.mem_Icc] at hj
    refine ⟨Finset.mem_coe.2 ((S.H n).c_mem j), ?_, (S.H n).c_frontier j, hY j hj.1 hj.2⟩
    have k1 := Price.abs_pos_sub_le ((S.H n).c l) φ' ((S.H n).c j) ((S.H n).c l)
    have k2 : pos ((S.H n).c l) φ' ((S.H n).c l) = 0 := by simp [pos]
    rw [k2, sub_zero] at k1
    refine (k1.trans (corner_dist (S.H n) l j)).trans (le_trans ?_ hs)
    have v1 : ((l - s : ℤ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have v2 : (j : ℝ) ≤ ((l + s : ℤ) : ℝ) := by exact_mod_cast hj.2
    push_cast at v1 v2
    rw [abs_le]
    constructor <;> linarith
  have h2 := Set.ncard_le_ncard h1 ((S.A n).finite_toSet.subset fun q hq => hq.1)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn, Int.card_Icc] at h2
  · omega
  · refine (c_injOn S h).mono fun j hj => ?_
    rw [Finset.coe_Icc] at hj
    exact ⟨l1.trans hj.1, hj.2.trans l2⟩

end Ge

/-- **Short stretches of the rim are flat.** -/
theorem flatRim : FlatRim := by
  intro S
  have hK := Ge.K₁_nonneg S
  have hlam := S.lam_pos
  obtain ⟨K, hKdef⟩ : ∃ K, K = Ge.K₁ S := ⟨_, rfl⟩
  rw [← hKdef] at hK
  refine ⟨K + 1, by linarith, fun x ρ ε hx hxl hρ h1 h2 hε => ?_⟩
  obtain ⟨κ, hκ0, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ε / 2 ∧ κ * (1 + 2 * ρ) ≤ ρ / 2 :=
    ⟨min 1 (min (ε / 2) (ρ / 2 / (1 + 2 * ρ))), lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  filter_upwards [Ge.near S (M := S.lam) hlam hκ0, Ge.ev_N S hρ, Ge.turn_in S, Ge.phi_lt S, Ge.under_hull S (M := S.lam + 2 * ρ + 1) (by positivity) (half_pos hρ),
    Ge.ev_R S ((22 + 2 * K * ρ) / ρ), Ge.ev_R S (1 / (ε * ρ)), Ge.ev_R S (2 / ε)] with n e1 e2 e3 e4 e5 e6 e7 e8
  have hR := Ge.R_pos S n
  rw [div_le_iff₀ hρ] at e6
  rw [div_le_iff₀ (by positivity)] at e7
  rw [div_le_iff₀ hε] at e8
  have hKρ : 0 ≤ K * ρ := by positivity
  -- the scale of the window
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S.R n * ρ := ⟨_, rfl⟩
  have hY1 : 22 + 2 * (K * ρ) ≤ Y := by rw [hY]; linarith
  have x1 : 2 * Y ≤ S.R n * x := by
    have := mul_le_mul_of_nonneg_left h1 hR.le
    rw [hY]
    linarith
  have x2 : S.R n * x + 2 * Y ≤ S.lam * S.R n := by
    have := mul_le_mul_of_nonneg_left h2 hR.le
    rw [hY]
    linarith
  have hN : S.lam * S.R n - Y ≤ S.N n := by
    have := (abs_le.1 e2).1
    rw [hY]
    linarith
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ S.R n * x ∧ S.R n * x < m + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, Y / 2 + 10 + K * ρ ≤ s ∧ (s : ℝ) < Y / 2 + 10 + K * ρ + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have s3 : (s : ℝ) ≤ Y := by linarith
  have ms : s < m := by
    have : (s : ℝ) < m := by linarith
    exact_mod_cast this
  have msN : m + s ≤ S.N n := by
    have : (m : ℝ) + s ≤ S.N n := by linarith
    exact_mod_cast this
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = S.a n + S.N n - m := ⟨_, rfl⟩
  have hl' : (l : ℝ) = S.a n + S.N n - m := by rw [hl]; push_cast; ring
  obtain ⟨d1, -, d3⟩ := e1 l (by rw [hl', sub_sub_cancel_left, abs_neg, Nat.abs_cast]; linarith)
  rw [hl', sub_sub_cancel] at d3
  have d2 : ‖e ((S.H n).α l + π) - e S.φ‖ ≤ κ := by
    rw [e_add_pi, ← neg_add', norm_neg]
    exact d1
  have line := fun j => Ge.corner_line S e3 (l := l) (j := j) (by omega) (by omega)
  rw [← hKdef] at line e3
  -- the levels and positions of the corners near `l`
  have near : ∀ j : ℤ, l - s ≤ j → j ≤ l + s →
      |pos ((S.H n).c l) ((S.H n).α l + π) ((S.H n).c j) - ((l : ℝ) - j)| ≤ K * ρ ∧ |lvl ((S.H n).c l) ((S.H n).α l + π) ((S.H n).c j)| ≤ K * ρ := by
    intro j j1 j2
    refine Ge.coords ((line j (by omega) (by omega)).trans ?_)
    have v1 : ((l - s : ℤ) : ℝ) ≤ j := by exact_mod_cast j1
    have v2 : (j : ℝ) ≤ ((l + s : ℤ) : ℝ) := by exact_mod_cast j2
    push_cast at v1 v2
    have v3 : |(j : ℝ) - l| ≤ S.R n * ρ := by
      rw [← hY, abs_le]
      constructor <;> linarith
    calc K / S.R n * |(j : ℝ) - l| ≤ K / S.R n * (S.R n * ρ) := mul_le_mul_of_nonneg_left v3 (by positivity)
      _ = K * ρ := by field_simp
  obtain ⟨s₀, s4, s5⟩ : ∃ s₀ : ℕ, (s₀ : ℝ) ≤ Y / 2 ∧ Y / 2 < s₀ + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have s6 : s₀ ≤ s := by
    have : (s₀ : ℝ) ≤ s := by linarith
    exact_mod_cast this
  refine ⟨(S.H n).c l, (S.H n).α l + π, 2 * s₀ + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have k1 : (S.H n).c l - (S.o n + (S.R n * x) • e S.φ) = ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) + ((m : ℝ) - S.R n * x) • e S.φ := by module
    have k2 : ‖((m : ℝ) - S.R n * x) • e S.φ‖ ≤ 1 := by
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [k1]
    have k3 := mul_le_mul_of_nonneg_right hκ2 hR.le
    linarith [norm_add_le ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) (((m : ℝ) - S.R n * x) • e S.φ)]
  · rw [dist_eq_norm]
    linarith
  · have k1 := tiltDist_triangle ((S.H n).α l + π) ((S.H n).α l) (S.β n)
    have k0 : tiltDist ((S.H n).α l + π) ((S.H n).α l) = 0 := Ge.tilt_zero (m := 1) (by push_cast; ring)
    have k2 := (tiltDist_le_abs ((S.H n).α l) (S.β n)).trans (e3 l (S.i n) (by omega) (by omega) (S.lo n) (S.hi n))
    rw [k0, zero_add] at k1
    have k3 := (le_div_iff₀ hR).1 (k1.trans k2)
    linarith
  · intro z hz _
    have k1 := (S.H n).side_normal l (left_mem_segment ℝ _ _) hz
    have k2 : e ((S.H n).α l + π + π / 2) = e ((S.H n).α l - π / 2) := by
      rw [← e_add_two_pi ((S.H n).α l - π / 2)]
      congr 1
      ring
    rw [lvl, k2]
    linarith
  · intro z hz
    rw [mem_slab, ← hY] at hz
    obtain ⟨z1, z2, z3⟩ := hz
    obtain ⟨u1, u2⟩ := near (l + s) (by omega) le_rfl
    obtain ⟨w1, w2⟩ := near (l - s) le_rfl (by omega)
    push_cast at u1 w1
    rw [show (l : ℝ) - (l + s) = -s by ring] at u1
    rw [show (l : ℝ) - (l - s) = s by ring] at w1
    have u3 := abs_le.1 u1
    have u4 := abs_le.1 u2
    have w3 := abs_le.1 w1
    have w4 := abs_le.1 w2
    refine Ge.under_chord (convex_convexHull ℝ _) (y := Price.pt ((S.H n).c l) ((S.H n).α l + π) (pos ((S.H n).c l) ((S.H n).α l + π) z) (-Y)) (X := Y / 2 + 10)
      (Y := K * ρ) ((S.H n).c_mem_hull (l + s)) ((S.H n).c_mem_hull (l - s)) ?_ (by linarith) (by linarith) u4.1 w4.1 (Price.pos_pt _ _ _ _)
      (by rw [Price.lvl_pt]; exact z2) z1 (by linarith)
    set P := pos ((S.H n).c l) ((S.H n).α l + π) z
    set y := Price.pt ((S.H n).c l) ((S.H n).α l + π) P (-Y)
    have hP : |P| ≤ Y := by linarith
    have hY0 : 0 ≤ Y := by linarith
    have r1 : dist y (S.o n) ≤ (S.lam + 2 * ρ + 1) * S.R n := by
      have k1 := Ge.dist_pt_le ((S.H n).c l) ((S.H n).α l + π) P (-Y)
      rw [abs_neg, abs_of_nonneg hY0] at k1
      have k2 : dist ((S.H n).c l) (S.o n) ≤ κ * S.R n + m := by
        rw [dist_eq_norm]
        have k3 := norm_add_le ((S.H n).c l - S.o n - (m : ℝ) • e S.φ) ((m : ℝ) • e S.φ)
        rw [sub_add_cancel, norm_smul, norm_e, mul_one, Real.norm_eq_abs, Nat.abs_cast] at k3
        linarith
      have k4 := mul_le_mul_of_nonneg_right hκ1 hR.le
      have k5 := dist_triangle y ((S.H n).c l) (S.o n)
      change dist y _ ≤ _ at k1
      have k6 : (S.lam + 2 * ρ + 1) * S.R n = S.lam * S.R n + 2 * Y + S.R n := by rw [hY]; ring
      linarith
    have o1 : pos (S.o n) S.φ (S.o n) = 0 := by simp [pos]
    have o2 : lvl (S.o n) S.φ (S.o n) = 0 := by simp [lvl]
    have r2 := (Price.abs_pos_sub_le (S.o n) S.φ y (S.o n)).trans r1
    have r3 := (Price.abs_lvl_sub_le (S.o n) S.φ y (S.o n)).trans r1
    rw [o1, sub_zero] at r2
    rw [o2, sub_zero] at r3
    refine e5 y r2 (abs_le.1 r3).1 ?_
    have r4 := Ge.deep_lvl (o := S.o n) (z₀ := (S.H n).c l) (P := P) d2 hY0
    change lvl (S.o n) S.φ y ≤ _ at r4
    have r5 := (abs_le.1 (Ge.coords d3).2).2
    have r6 := mul_le_mul_of_nonneg_left hP hκ0.le
    have r7 : κ * S.R n + κ * Y + κ * Y ≤ Y / 2 := by
      have := mul_le_mul_of_nonneg_right hκ3 hR.le
      rw [hY]
      linarith
    have r8 : ρ / 2 * S.R n = Y / 2 := by rw [hY]; ring
    rw [r8]
    linarith
  · push_cast
    have k1 : ε * S.R n * ρ = S.R n * (ε * ρ) := by ring
    rw [k1, ← hY, abs_le]
    constructor <;> linarith
  · refine Nat.cast_le.2 (Ge.count_corners S e4 (s := s₀) (by omega) (by omega) (by rw [← hY]; exact s4) fun j j1 j2 => ?_)
    have := (abs_le.1 (near j (by omega) (by omega)).2).1
    linarith

end

end E99Hoop.Block
