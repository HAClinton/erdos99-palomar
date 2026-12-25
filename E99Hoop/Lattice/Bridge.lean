module

public import E99Hoop.Lattice.Near

@[expose] public section

/-!
# One lattice on a clean disk: from the triangulation to waves on the grid (Lean push HD2, helper hb)

`wavesExist : LocRigid → CoverOfClean → WavesExist`. At each node a lattice that fits there is chosen, with its direction within 30° of `θ`; `δ n` is its
tilt and `u i n` its `i`-th wave over that of `(θ, o)`.
- `step_core`: along a step the tilts agree and the waves are plane up to the local excess, unless both tilts are at least 1/3.
- `fit_core`: if `(θ, o)` itself fits at the node, the tilt is small and the wave with the cut-off is near 1.
- `tilt_core`, `conv_core`: if the waves are near those of `(θ', o')` at the node and its three successors, `(θ', o')` fits at the node.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat.WB

noncomputable section

/- ### Clean disks -/

theorem CleanOn.mono {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (h : CleanOn 𝒯 U) (hVU : V ⊆ U) : CleanOn 𝒯 V :=
  ⟨fun T hT hm => h.1 T hT (hm.mono (Set.inter_subset_inter_right _ hVU)), hVU.trans h.2⟩

theorem exMeet_nonneg {𝒯 : Finset (Finset ℝ²)} {U : Set ℝ²} (h : CleanOn 𝒯 U) : 0 ≤ exMeet 𝒯 U := by
  classical
  rw [exMeet]
  refine Finset.sum_nonneg fun T hT => ?_
  rw [Finset.mem_filter] at hT
  exact (h.1 T hT.1 hT.2).exF_nonneg

theorem exMeet_mono {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (h : CleanOn 𝒯 U) (hVU : V ⊆ U) : exMeet 𝒯 V ≤ exMeet 𝒯 U := by
  classical
  rw [exMeet, exMeet]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T hT _ => ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.mono (Set.inter_subset_inter_right _ hVU)⟩
  · rw [Finset.mem_filter] at hT
    exact (h.1 T hT.1 hT.2).exF_nonneg

theorem ball_sub {z w : ℝ²} {r s : ℝ} (h : dist w z + r ≤ s) : Metric.closedBall w r ⊆ Metric.closedBall z s :=
  Metric.closedBall_subset_closedBall' (by linarith)

/-- With `ρ ≥ 1` every lattice fits. -/
theorem fit_big {Y : Set ℝ²} {z : ℝ²} {ρ r : ℝ} (hR : Rig Y z ρ) (hr : 1 ≤ r) (θ : ℝ) (o : ℝ²) : LocFit Y z θ o r := by
  constructor
  · intro y _ _
    obtain ⟨p, hp, h⟩ := unitLattice_cover θ o y
    exact ⟨p, hp, h.trans hr⟩
  · intro p _ hd
    obtain ⟨y, hy, h⟩ := hR.1 p hd
    exact ⟨y, hy, by rw [dist_comm]; exact h.trans hr⟩

/- ### The step -/

theorem abs_int_ge {k : ℤ} (hk : k ≠ 0) : π / 3 ≤ |(k : ℝ) * (π / 3)| := by
  have h : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hp := Real.pi_pos
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < π / 3 by positivity)]
  nlinarith

theorem step_core {Y : Set ℝ²} {z z' o₁ o₂ : ℝ²} {θ δ δ' ρ : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 1000)
    (h : LocFit Y z (θ + δ) o₁ ρ) (h' : LocFit Y z' (θ + δ') o₂ ρ) (hz : dist z' z ≤ 1) (hδ : |δ| ≤ π / 6) (hδ' : |δ'| ≤ π / 6) :
    (chi δ = 0 ∧ chi δ' = 0) ∨ (|δ' - δ| ≤ 8 * ρ ∧ ∀ i, ‖bw (θ + δ') o₂ i z' - bw (θ + δ) o₁ i z'‖ ≤ 256 * ρ) := by
  obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
  obtain ⟨⟨k, hk⟩, p, hp, p', hp', hpz, hpp⟩ := pair h h' (by rw [dist_comm]; exact hz) hy hyz h0 h0 (by linarith)
  rw [add_sub_add_left_eq_sub] at hk
  by_cases hk0 : k = 0
  · right
    rw [hk0, Int.cast_zero, zero_mul, sub_zero] at hk
    have h2 : |δ' - δ| ≤ 8 * ρ := by linarith
    refine ⟨h2, fun i => ?_⟩
    have h3 := bw_near (s := 8 * ρ) (by rw [add_sub_add_left_eq_sub]; exact h2) hp hp' (by linarith) i z'
    have h4 : dist z' p ≤ 3 := by linarith [dist_triangle z' z p, dist_comm p z]
    nlinarith
  · left
    have h2 := abs_int_ge hk0
    have h3 := Real.pi_gt_d2
    have h4 := abs_sub_abs_le_abs_sub ((k : ℝ) * (π / 3)) (δ' - δ)
    rw [abs_sub_comm ((k : ℝ) * (π / 3))] at h4
    have h5 := abs_sub δ' δ
    exact ⟨chi_eq_zero (by linarith), chi_eq_zero (by linarith)⟩

/- ### A lattice that fits at the node -/

theorem fit_core {Y : Set ℝ²} {z o o₁ : ℝ²} {θ δ ρ r : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (hr : 0 ≤ r)
    (h : LocFit Y z (θ + δ) o₁ ρ) (h' : LocFit Y z θ o r) (hδ : |δ| ≤ π / 6) :
    |δ| ≤ 200 * (r + ρ) ∧ ∀ i, ‖(chi δ : ℂ) * rel θ o (θ + δ) o₁ i z - 1‖ ≤ 200 * (r + ρ) := by
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  by_cases hs : r + ρ ≤ 1 / 100
  · obtain ⟨y, hy, hyz⟩ := hR.1 z (by rw [dist_self]; norm_num)
    obtain ⟨⟨k, hk⟩, p, hp, p', hp', hpz, hpp⟩ := pair h' h (by rw [dist_self]; norm_num) hy hyz hr h0 (by linarith)
    rw [add_sub_cancel_left] at hk
    have hk0 : k = 0 := by
      by_contra hk0
      have h2 := abs_int_ge hk0
      have h5 := abs_sub_abs_le_abs_sub ((k : ℝ) * (π / 3)) δ
      rw [abs_sub_comm ((k : ℝ) * (π / 3))] at h5
      linarith
    rw [hk0, Int.cast_zero, zero_mul, sub_zero] at hk
    refine ⟨by linarith, fun i => ?_⟩
    rw [chi_eq_one (by linarith), Complex.ofReal_one, one_mul, ← rel_self θ o i z, norm_rel_sub]
    have h5 := bw_near (s := 4 * (r + ρ)) (by rw [add_sub_cancel_left]; exact hk) hp hp' (by linarith) i z
    have h6 : dist z p ≤ 2 := by rw [dist_comm]; exact hpz
    nlinarith
  · rw [not_le] at hs
    refine ⟨by linarith, fun i => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_rel, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _)]
    linarith [chi_le_one δ]

/- ### The converse -/

theorem uncut {c t : ℝ} {u w : ℂ} (hc : c ≤ 1) (hc0 : 0 ≤ c) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ‖(c : ℂ) * u - w‖ ≤ t) :
    1 - t ≤ c ∧ ‖u - w‖ ≤ 2 * t := by
  have h1 : ‖(c : ℂ) * u‖ = c := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hc0]
  have h2 : 1 - t ≤ c := by
    have := norm_sub_norm_le w ((c : ℂ) * u)
    rw [norm_sub_rev, h1, hw] at this
    linarith
  refine ⟨h2, ?_⟩
  have h3 : u - w = ((1 - c : ℝ) : ℂ) * u + ((c : ℂ) * u - w) := by push_cast; ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

theorem ph_sub (δ : ℝ) : ph δ 1 - ph δ 2 = -(4 * π * Real.sin δ) := by
  have h1 : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.cos (2 * π * 2 / 3) = -(1 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have h4 : Real.sin (2 * π * 2 / 3) = -(√3 / 2) := by
    rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  simp only [ph, Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat, mul_one, Real.cos_add, h1, h2, h3, h4, two_div_sqrt3]
  linear_combination (-(4 * π * Real.sin δ) / 3) * sqrt3_sq

theorem norm_cw_neg_sub (x y : ℝ) : ‖cw (-x) - cw (-y)‖ = ‖cw x - cw y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cw_sub_sq, norm_cw_sub_sq, ← Real.cos_neg]
  congr 3
  ring

/-- The factors along the three steps determine a small tilt. -/
theorem tilt_core {δ ω s : ℝ} (hδ : |δ| ≤ 1 / 3) (hω : |ω| ≤ 1 / 100) (hs : s ≤ 1 / 1000) (h : ∀ k, ‖zt δ k - zt ω k‖ ≤ 4 * s) :
    |δ - ω| ≤ 4 * s := by
  have hs0 : 0 ≤ s := by linarith [(norm_nonneg _).trans (h 0)]
  have a1 : ‖cw (ph δ 1) - cw (ph ω 1)‖ ≤ 4 * s := h 1
  have a2 : ‖cw (ph δ 2) - cw (ph ω 2)‖ ≤ 4 * s := h 2
  have a3 : ‖cw (ph δ 1 - ph δ 2) - cw (ph ω 1 - ph ω 2)‖ ≤ 8 * s := by
    rw [sub_eq_add_neg (ph δ 1), sub_eq_add_neg (ph ω 1), cw_add, cw_add]
    have e1 : cw (ph δ 1) * cw (-ph δ 2) - cw (ph ω 1) * cw (-ph ω 2) =
        (cw (ph δ 1) - cw (ph ω 1)) * cw (-ph δ 2) + cw (ph ω 1) * (cw (-ph δ 2) - cw (-ph ω 2)) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_cw, norm_cw, norm_cw_neg_sub]
    linarith
  obtain ⟨m, hm⟩ := cw_near a3
  rw [ph_sub, ph_sub] at hm
  have hp := Real.pi_gt_three
  have b1 : |Real.sin δ| ≤ 1 / 3 := Real.abs_sin_le_abs.trans hδ
  have b2 : |Real.sin ω| ≤ 1 / 100 := Real.abs_sin_le_abs.trans hω
  have hm0 : m = 0 := by
    by_contra hm0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h2 : |2 * π * (m : ℝ)| ≤ 16 * s + 4 * π * (1 / 3 + 1 / 100) := by
      rw [show 2 * π * (m : ℝ) = -(-(4 * π * Real.sin δ) - -(4 * π * Real.sin ω) - 2 * π * m) + 4 * π * (Real.sin ω - Real.sin δ) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 4 * π by positivity)]
      have h3 := abs_sub (Real.sin ω) (Real.sin δ)
      nlinarith
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at h2
    nlinarith
  have b3 : |Real.sin δ - Real.sin ω| ≤ 4 / 3 * s := by
    rw [hm0, Int.cast_zero, mul_zero, sub_zero, show -(4 * π * Real.sin δ) - -(4 * π * Real.sin ω) = -(4 * π * (Real.sin δ - Real.sin ω)) by ring,
      abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 4 * π by positivity)] at hm
    nlinarith [abs_nonneg (Real.sin δ - Real.sin ω)]
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two] at b3
  have c1 := abs_le.1 hδ
  have c2 := abs_le.1 hω
  have c3 : 9 / 10 ≤ |Real.cos ((δ + ω) / 2)| := by
    refine le_trans ?_ (le_abs_self _)
    have := Real.one_sub_sq_div_two_le_cos (x := (δ + ω) / 2)
    nlinarith
  have c4 : 3 / 5 * |(δ - ω) / 2| ≤ |Real.sin ((δ - ω) / 2)| := by
    have h1 : |(δ - ω) / 2| ≤ π / 2 := by
      rw [abs_le]
      constructor <;> linarith
    refine le_trans ?_ (Real.mul_abs_le_abs_sin h1)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have c5 : |(δ - ω) / 2| = |δ - ω| / 2 := by rw [abs_div, abs_two]
  rw [c5] at c4
  have c6 : 0 ≤ |δ - ω| := abs_nonneg _
  have c7 := mul_le_mul c4 c3 (by norm_num) (abs_nonneg _)
  nlinarith

theorem conv_core {Y : Set ℝ²} {z o' o₁ : ℝ²} {θ₁ θ' ρ s : ℝ} (hR : Rig Y z ρ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ s) (hs : s ≤ 1 / 10000)
    (h : LocFit Y z θ₁ o₁ ρ) (hθ : |θ' - θ₁| ≤ 4 * s) (hb : ∀ i, ‖bw θ₁ o₁ i z - bw θ' o' i z‖ ≤ 2 * s) : LocFit Y z θ' o' (1000 * s) := by
  obtain ⟨p, hp, hpz⟩ := unitLattice_cover θ₁ o₁ z
  have key : ∀ i, ‖bw θ' o' i p - 1‖ ≤ 66 * s := by
    intro i
    have h2 : ‖bw θ' o' i p - 1‖ = ‖bw θ' o' i z - bw θ' p i z‖ := by
      rw [bw_shift θ' o' p i z, show bw θ' p i z * bw θ' o' i p - bw θ' p i z = bw θ' p i z * (bw θ' o' i p - 1) by ring, norm_mul, norm_bw, one_mul]
    have h3 := bw_near hθ hp (self_mem_unitLattice θ' p) (by rw [dist_self]; linarith) i z
    have h4 := norm_sub_le_norm_sub_add_norm_sub (bw θ' o' i z) (bw θ₁ o₁ i z) (bw θ' p i z)
    have h5 := hb i
    have h6 := norm_sub_rev (bw θ' o' i z) (bw θ₁ o₁ i z)
    have h7 := norm_sub_rev (bw θ₁ o₁ i z) (bw θ' p i z)
    rw [h2]
    nlinarith
  obtain ⟨p', hp', hpp⟩ := exists_site key
  refine (fit_near hR h0 (by linarith) h (s := 66 * s) (by linarith) (by linarith) hp hp' (by rw [dist_comm]; linarith) hpp).mono ?_
  linarith

end

end E99Hoop.Lat.WB

namespace E99Hoop.Lat

open WB

/-- **From the triangulation to waves.** -/
theorem wavesExist (h1 : LocRigid) (h2 : CoverOfClean) : WavesExist := by
  obtain ⟨K₀, hK₀, hrig⟩ := h1
  refine ⟨10000 * K₀, by linarith, ?_⟩
  intro Y 𝒯 x θ o D hD hsep hdel hclean
  have hc : ∀ n ∈ HX D, CleanOn 𝒯 (Metric.closedBall (nd θ x n) 60) := by
    intro n hn
    refine CleanOn.mono hclean (ball_sub ?_)
    linarith [dist_nd_le (θ := θ) x hn (by linarith)]
  have hloc : ∀ n ∈ HX D, 0 ≤ locEx 𝒯 (nd θ x n) := fun n hn => exMeet_nonneg (hc n hn)
  have hfit : ∀ n ∈ HX D, ∀ w, dist w (nd θ x n) ≤ 1 → ∃ (θ₁ : ℝ) (o₁ : ℝ²),
      LocFit Y w θ₁ o₁ (K₀ * exMeet 𝒯 (Metric.closedBall w 50)) := by
    intro n hn w hw
    exact hrig Y 𝒯 w hsep hdel (CleanOn.mono (hc n hn) (ball_sub (by linarith)))
  have hex : ∀ n ∈ HX D, ∀ w, dist w (nd θ x n) ≤ 1 → K₀ * exMeet 𝒯 (Metric.closedBall w 50) ≤ K₀ * locEx 𝒯 (nd θ x n) := by
    intro n hn w hw
    exact mul_le_mul_of_nonneg_left (exMeet_mono (hc n hn) (ball_sub (by linarith))) (by linarith)
  have hRig : ∀ n ∈ HX D, Rig Y (nd θ x n) (K₀ * locEx 𝒯 (nd θ x n)) := by
    intro n hn
    constructor
    · intro w hw
      exact h2 Y 𝒯 _ w hdel (hc n hn) (Metric.mem_closedBall.2 (by linarith))
    · intro w hw
      obtain ⟨θ₁, o₁, h⟩ := hfit n hn w hw
      exact ⟨θ₁, o₁, h.mono (hex n hn w hw)⟩
  have hpick : ∀ n : G, ∃ q : ℝ × ℝ², |q.1| ≤ π / 6 ∧
      (n ∈ HX D → LocFit Y (nd θ x n) (θ + q.1) q.2 (K₀ * exMeet 𝒯 (Metric.closedBall (nd θ x n) 50))) := by
    intro n
    by_cases hn : n ∈ HX D
    · obtain ⟨θ₁, o₁, h⟩ := hfit n hn _ (by rw [dist_self]; norm_num)
      obtain ⟨δ, hδ, he⟩ := pick θ θ₁ o₁
      refine ⟨(δ, o₁), hδ, fun _ => ?_⟩
      rw [LocFit] at h ⊢
      rw [he]
      exact h
    · exact ⟨(0, 0), by rw [abs_zero]; positivity, fun h => absurd h hn⟩
  choose q hq hqf using hpick
  classical
  set δ : G → ℝ := fun n => (q n).1 with hδdef
  set u : Fin 3 → G → ℂ := fun i n => rel θ o (θ + δ n) (q n).2 i (nd θ x n) with hudef
  set μ : G → ℝ := fun n => if n ∈ HX D then 10000 * K₀ * locEx 𝒯 (nd θ x n) else 0 with hμdef
  have hμ : ∀ n ∈ HX D, μ n = 10000 * K₀ * locEx 𝒯 (nd θ x n) := fun n hn => if_pos hn
  have hπ := Real.pi_lt_d2
  have hu : ∀ i n, ‖u i n‖ = 1 := fun i n => norm_rel _ _ _ _ _ _
  have hself : ∀ n ∈ HX D, LocFit Y (nd θ x n) (θ + δ n) (q n).2 (K₀ * locEx 𝒯 (nd θ x n)) := by
    intro n hn
    exact (hqf n hn).mono (hex n hn _ (by rw [dist_self]; norm_num))
  have hstep : ∀ n ∈ HX D, ∀ j, n + E j ∈ HX D → (chi (δ n) = 0 ∧ chi (δ (n + E j)) = 0) ∨
      (|δ (n + E j) - δ n| ≤ μ n ∧ ∀ i, ‖u i (n + E j) - zt (δ n) (i - j) * u i n‖ ≤ μ n) := by
    intro n hn j hnj
    have hdist := dist_nd_step θ x n j
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    have hu' : ∀ i, u i (n + E j) - zt (δ n) (i - j) * u i n = rel θ o (θ + δ (n + E j)) (q (n + E j)).2 i (nd θ x (n + E j)) -
        rel θ o (θ + δ n) (q n).2 i (nd θ x (n + E j)) := fun i => by rw [rel_step θ o x (δ n)]
    rw [hμ n hn]
    by_cases hs : K₀ * locEx 𝒯 (nd θ x n) ≤ 1 / 1000
    · rcases step_core (hRig n hn) hρ0 hs (hself n hn) ((hqf _ hnj).mono (hex n hn _ hdist.le)) hdist.le (hq n) (hq _) with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.1.trans (by linarith), fun i => ?_⟩
        rw [hu', norm_rel_sub]
        exact (h.2 i).trans (by linarith)
    · rw [not_le] at hs
      refine Or.inr ⟨?_, fun i => ?_⟩
      · have a1 := abs_sub (δ (n + E j)) (δ n)
        have a2 : |δ n| ≤ π / 6 := hq n
        have a3 : |δ (n + E j)| ≤ π / 6 := hq _
        linarith
      · rw [hu']
        refine (norm_sub_le _ _).trans ?_
        rw [norm_rel, norm_rel]
        linarith
  refine ⟨δ, u, μ, ⟨?_, hu, ?_, ?_, hstep⟩, hμ, ?_, ?_⟩
  · intro n
    have : |δ n| ≤ π / 6 := hq n
    linarith
  · intro n
    exact rel_prod _ _ _ _ _
  · intro n
    by_cases hn : n ∈ HX D
    · rw [hμ n hn]
      exact mul_nonneg (by linarith) (hloc n hn)
    · exact (if_neg hn).ge
  · intro n hn r hr hfr
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    obtain ⟨a1, a2⟩ := fit_core (hRig n hn) hρ0 hr (hself n hn) hfr (hq n)
    have a3 : 200 * (r + K₀ * locEx 𝒯 (nd θ x n)) ≤ 10000 * K₀ * (r + μ n) := by
      rw [hμ n hn]
      have b1 : 1 * (r + 10000 * K₀ * locEx 𝒯 (nd θ x n)) ≤ K₀ * (r + 10000 * K₀ * locEx 𝒯 (nd θ x n)) :=
        mul_le_mul_of_nonneg_right hK₀ (by linarith)
      linarith
    exact ⟨a1.trans a3, fun i => (a2 i).trans a3⟩
  · intro θ' o' hθ' n hn hnj t ht hw hwj
    have hρ0 : 0 ≤ K₀ * locEx 𝒯 (nd θ x n) := mul_nonneg (by linarith) (hloc n hn)
    have hμn := hμ n hn
    have hμ0 : 0 ≤ μ n := by rw [hμn]; linarith
    have hbig : 10000 * (t + μ n) ≤ 10000 * K₀ * (t + μ n) := by
      have := mul_le_mul_of_nonneg_right hK₀ (show 0 ≤ t + μ n by linarith)
      linarith
    by_cases hs : t + μ n ≤ 1 / 10000
    · obtain ⟨ω, rfl⟩ : ∃ ω, θ' = θ + ω := ⟨θ' - θ, by ring⟩
      rw [add_sub_cancel_left] at hθ'
      have a1 : ∀ i, 1 - t ≤ chi (δ n) ∧ ‖u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ 2 * t :=
        fun i => uncut (chi_le_one _) (chi_nonneg _) (hu i n) (norm_rel _ _ _ _ _ _) (hw i)
      have a2 : ∀ i j, ‖u i (n + E j) - rel θ o (θ + ω) o' i (nd θ x (n + E j))‖ ≤ 2 * t :=
        fun i j => (uncut (chi_le_one _) (chi_nonneg _) (hu i _) (norm_rel _ _ _ _ _ _) (hwj i j)).2
      have hchi : chi (δ n) ≠ 0 := by
        have := (a1 0).1
        intro h
        linarith
      have a3 : ∀ k, ‖zt (δ n) k - zt ω k‖ ≤ 4 * (t + μ n) := by
        intro k
        rcases hstep n hn 0 (hnj 0) with h | h
        · exact absurd h.1 hchi
        · have b1 := h.2 k
          have b2 := a2 k 0
          have b3 := (a1 k).2
          rw [rel_step] at b2
          rw [sub_zero] at b1 b2
          have b4 : (zt (δ n) k - zt ω k) * u k n = -(u k (n + E 0) - zt (δ n) k * u k n) +
              (u k (n + E 0) - zt ω k * rel θ o (θ + ω) o' k (nd θ x n)) - zt ω k * (u k n - rel θ o (θ + ω) o' k (nd θ x n)) := by ring
          have b5 : ‖zt (δ n) k - zt ω k‖ = ‖(zt (δ n) k - zt ω k) * u k n‖ := by rw [norm_mul, hu, mul_one]
          rw [b5, b4]
          refine (norm_sub_le _ _).trans ?_
          have b6 := norm_add_le (-(u k (n + E 0) - zt (δ n) k * u k n)) (u k (n + E 0) - zt ω k * rel θ o (θ + ω) o' k (nd θ x n))
          rw [norm_neg] at b6
          rw [norm_mul, norm_zt, one_mul]
          linarith
      have a4 := tilt_core (abs_lt_of_chi_ne hchi).le hθ' (by linarith) a3
      refine (conv_core (s := t + μ n) (hRig n hn) hρ0 (by linarith) hs (hself n hn) ?_ fun i => ?_).mono (by linarith)
      · rw [add_sub_add_left_eq_sub, abs_sub_comm]
        exact a4
      · rw [← norm_rel_sub θ o]
        exact (a1 i).2.trans (by linarith)
    · rw [not_le] at hs
      exact fit_big (hRig n hn) (by linarith) _ _

end E99Hoop.Lat
