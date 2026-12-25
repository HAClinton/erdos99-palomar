module

public import E99Hoop.Lattice.Step
public import E99Hoop.Lattice.Rigid
public import E99Hoop.Lattice.Bridge
public import E99Hoop.Lattice.Turn
public import E99Hoop.Lattice.Centre

@[expose] public section

/-!
# One lattice on a clean disk: one step in the plane (`LDTWO:STEP`, step 4; Lean push HD2)

- `sum_net`: sums over the net of nodes are sums over the hexagon.
- `conc_step`: a lattice that fits on the net of size `R` round `x` in mean up to `ε₁` can be replaced by one that fits on its own net of size up to `1.01 R`
  in mean up to `C κ`. The new lattice is the old one turned by an angle of at most `1/(100R)` round `x` and shifted.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

theorem sum_net (θ : ℝ) (x : ℝ²) (r : ℝ) (f : ℝ² → ℝ) : ∑ z ∈ net θ x r, f z = ∑ n ∈ HX r, f (nd θ x n) := by
  classical
  rw [net, Finset.sum_image fun _ _ _ _ h => (netFacts θ x r).2.2.2 h]

/-- Data at the nodes give a fit on the net. -/
theorem goodOn_of_nodes {Y : Set ℝ²} {θ : ℝ} {o : ℝ²} {θ₁ : ℝ} {x : ℝ²} {r m : ℝ} (f : G → ℝ) (h0 : ∀ n ∈ HX r, 0 ≤ f n)
    (h1 : ∀ n ∈ HX r, LocFit Y (nd θ₁ x n) θ o (f n)) (hm : ∑ n ∈ HX r, f n ≤ m) : GoodOn Y θ o (net θ₁ x r) m := by
  classical
  have hinj := (netFacts θ₁ x r).2.2.2
  refine ⟨fun z => f (Function.invFun (nd θ₁ x) z), ?_, ?_⟩
  · intro z hz
    rw [net, Finset.mem_image] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    simp only [Function.leftInverse_invFun hinj n]
    exact ⟨h0 n hn, h1 n hn⟩
  · rw [sum_net]
    simp only [Function.leftInverse_invFun hinj _]
    exact hm

theorem norm_e_sub_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  have h1 : ‖e a - e b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
    rw [norm_sq_eq, Real.cos_sub]
    simp only [PiLp.sub_apply, e_zero_coord, e_one_coord]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
  have h2 := Real.one_sub_sq_div_two_le_cos (x := a - b)
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [h1, sq_abs]
  linarith

/-- Turning the grid by a small angle moves the nodes little. -/
theorem dist_nd_turn (θ ω : ℝ) (x : ℝ²) {n : G} {r : ℝ} (hr : 0 ≤ r) (hn : n ∈ HX r) : dist (nd (θ + ω) x n) (nd θ x n) ≤ 2 * r * |ω| := by
  obtain ⟨h1, h2⟩ := HX_coord hn
  have e1 : nd (θ + ω) x n - nd θ x n = (n.1 : ℝ) • (dv (θ + ω) 0 - dv θ 0) + (n.2 : ℝ) • (dv (θ + ω) 1 - dv θ 1) := by
    rw [nd, nd]
    module
  have h3 : ∀ i, ‖dv (θ + ω) i - dv θ i‖ ≤ |ω| := fun i => by
    rw [dv, dv]
    refine (norm_e_sub_le _ _).trans (le_of_eq ?_)
    congr 1
    ring
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have a1 := mul_le_mul h1 (h3 0) (norm_nonneg _) (by positivity)
  have a2 := mul_le_mul h2 (h3 1) (norm_nonneg _) (by positivity)
  have a3 : 0 ≤ r * |ω| := by positivity
  linarith

/-- The net of a turned lattice is covered by a slightly larger net of the old one. -/
theorem cover_turn {θ ω : ℝ} {x : ℝ²} {r s : ℝ} (hr : 0 ≤ r) (hω : 2 * r * |ω| ≤ 1) (hs : r + 16 ≤ s) :
    ∀ z ∈ net (θ + ω) x r, ∀ w : ℝ², dist w z ≤ 6 → ∃ a ∈ net θ x s, dist w a ≤ 1 := by
  classical
  intro z hz w hw
  rw [net, Finset.mem_image] at hz
  obtain ⟨n, hn, rfl⟩ := hz
  obtain ⟨p, hp, hwp⟩ := unitLattice_cover (θ + π / 2) x w
  obtain ⟨k, rfl⟩ := exists_nd_of_mem hp
  refine ⟨nd θ x k, Finset.mem_image_of_mem _ ?_, hwp⟩
  have h1 := dist_nd_turn θ ω x hr hn
  have h2 : dist (nd θ x k) (nd θ x n) ≤ 8 := by
    have t1 := dist_triangle (nd θ x k) w (nd θ x n)
    have t2 := dist_triangle w (nd (θ + ω) x n) (nd θ x n)
    rw [dist_comm (nd θ x k) w] at t1
    linarith
  have h3 := hN_le_dist θ x (k - n)
  have h4 : dist (nd θ x (k - n)) x = dist (nd θ x k) (nd θ x n) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    simp only [nd, Prod.fst_sub, Prod.snd_sub]
    push_cast
    module
  rw [h4] at h3
  have h5 := hN_add n (k - n)
  rw [add_sub_cancel] at h5
  have h6 : (hN k : ℝ) ≤ hN n + hN (k - n) := by exact_mod_cast h5
  rw [mem_HX] at hn ⊢
  linarith

theorem sum_succ_le {f : G → ℝ} (hf : ∀ n, 0 ≤ f n) (j : Fin 3) {r s : ℝ} (h : r + 2 ≤ s) : ∑ n ∈ HX r, f (n + E j) ≤ ∑ n ∈ HX s, f n := by
  refine sum_shift_le f hf (E j) ?_
  have := hN_smul_E 1 j
  rw [one_smul] at this
  rw [this]
  push_cast
  linarith

set_option maxHeartbeats 800000 in
/-- **One step in the plane.** -/
theorem conc_step : ∃ ε₁ > 0, ∃ Λ₁ : ℝ, 0 < Λ₁ ∧ ∀ B : ℝ, 1 ≤ B → ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ κ R r' : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ B * κ * R → 1600 ≤ R →
    0 ≤ r' → r' ≤ 101 / 100 * R →
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (x : ℝ²) (θ : ℝ) (o : ℝ²), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x R) →
    Λ₁ * exMeet 𝒯 (Metric.closedBall x R) ≤ κ ^ 2 * R → GoodOn Y θ o (net θ x R) (ε₁ * R ^ 2) →
    ∃ (θ' : ℝ) (o' : ℝ²), GoodOn Y θ' o' (net θ' x r') (C * (κ * R ^ 2)) := by
  obtain ⟨Kw, hKw, hwav⟩ := wavesExist locRigid coverOfClean
  obtain ⟨Cs, hCs, hsum⟩ := sumLocEx
  obtain ⟨Kt, hKt, hturn⟩ := turnLattice
  obtain ⟨Ct, hCt, htrans⟩ := transfer
  obtain ⟨ε₀, hε₀, habs⟩ := abs_step
  have hKw0 : 0 < Kw := by linarith
  refine ⟨ε₀ / (2 * Kw), by positivity, Kw * Cs + 1, by positivity, fun B hB => ?_⟩
  obtain ⟨C0, κ₀, hC0, hκ₀, hstep⟩ := habs B hB
  have hB0 : 0 < B := by linarith
  set C1 : ℝ := C0 + 7 * (Kt * 2 * B) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨Ct * (Kw * (12 * C1 + 1)), min κ₀ (min 1 (ε₀ / (2 * Kw))), by positivity, by positivity, ?_⟩
  intro κ R r' hκ hκ0 hR hR16 hr0 hr' Y 𝒯 x θ o hY hD hcl hex hgood
  have k1 : κ ≤ κ₀ := hκ0.trans (min_le_left _ _)
  have k2 : κ ≤ 1 := hκ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ ≤ ε₀ / (2 * Kw) := hκ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR0 : 0 < R := by linarith
  have hsub : Metric.closedBall x (3 / 5 * (6 / 5 * R) + 62) ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by linarith)
  have hcl' : CleanOn 𝒯 (Metric.closedBall x (3 / 5 * (6 / 5 * R) + 62)) := WB.CleanOn.mono hcl hsub
  obtain ⟨δ, u, μ, hW, hμ, hfit, hconv⟩ := hwav Y 𝒯 x θ o (6 / 5 * R) (by linarith) hY hD hcl'
  have hex0 : 0 ≤ exMeet 𝒯 (Metric.closedBall x R) := exMeet_nonneg hcl
  have hM : ∑ n ∈ HX (6 / 5 * R), μ n ≤ κ ^ 2 * R := by
    refine le_trans ?_ hex
    rw [Finset.sum_congr rfl hμ, ← Finset.mul_sum]
    have h1 := hsum Y 𝒯 x θ (6 / 5 * R) (by linarith) hD hcl'
    have h2 := WB.exMeet_mono hcl hsub
    calc Kw * _ ≤ Kw * (Cs * exMeet 𝒯 (Metric.closedBall x R)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCs)) hKw0.le
      _ ≤ _ := by linarith
  have hκR : κ ^ 2 * R ≤ κ * R ^ 2 := by
    calc κ ^ 2 * R = κ * (κ * R) := by ring
      _ ≤ κ * (1 * R * R) := by
        have : κ * R ≤ 1 * R * R := by nlinarith
        gcongr
      _ = _ := by ring
  have hin : ∀ {s : ℝ}, s ≤ 6 / 5 * R → ∑ n ∈ HX s, μ n ≤ κ ^ 2 * R := fun hs =>
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hs) fun n _ _ => hW.nonneg n).trans hM
  -- the old lattice gives waves near 1
  have hone : ∀ i, ∑ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ ε₀ * R ^ 2 := by
    intro i
    obtain ⟨d, hd1, hd2⟩ := hgood
    rw [sum_net] at hd2
    have h1 : ∀ n ∈ HX R, ‖wv δ u i n - 1‖ ≤ Kw * (d (nd θ x n) + μ n) := by
      intro n hn
      have hz : nd θ x n ∈ net θ x R := mem_net.2 ⟨n, hn, rfl⟩
      exact (hfit n (HX_mono (by linarith) hn) _ (hd1 _ hz).1 (hd1 _ hz).2).2 i
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 := hin (s := R) (by linarith)
    have h3 : κ * R ^ 2 ≤ ε₀ / (2 * Kw) * R ^ 2 := by gcongr
    calc Kw * _ ≤ Kw * (ε₀ / (2 * Kw) * R ^ 2 + ε₀ / (2 * Kw) * R ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hKw0.le
          linarith
      _ = ε₀ * R ^ 2 := by field_simp; ring
  obtain ⟨l, c, hc1, hc2, hl, hs⟩ := hstep κ R hκ k1 hR δ u μ hW hM hone
  have hl1 : |l| ≤ 1 / 100 := by
    refine le_trans ?_ hl
    exact le_mul_of_one_le_right (abs_nonneg l) (by linarith)
  obtain ⟨ω, o', hω, hrel⟩ := hturn θ o x l c hl1 hc1 hc2
  have hl2 : l ^ 2 * R ≤ B * κ := by
    have a1 : l ^ 2 * R * R ≤ B * κ * R := by
      calc l ^ 2 * R * R = (|l| * R) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) (hl.trans (by norm_num))
        _ ≤ _ := hR
    exact le_of_mul_le_mul_right a1 hR0
  -- waves near those of the new lattice
  set T : G → ℝ := fun n => ∑ i, ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ with hT
  have hT0 : ∀ n, 0 ≤ T n := fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTi : ∀ i n, ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ T n := fun i n =>
    Finset.single_le_sum (f := fun i => ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hTs : ∑ n ∈ HX (105 / 100 * R), T n ≤ 3 * C1 * (κ * R ^ 2) := by
    rw [hT, Finset.sum_comm]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ C1 * (κ * R ^ 2) := by
      intro i _
      have h2 : ∀ n ∈ HX (105 / 100 * R), ‖wv δ u i n - rel θ o (θ + ω) o' i (nd θ x n)‖ ≤ ‖wv δ u i n - plane l c i n‖ + Kt * 2 * (B * κ) := by
        intro n hn
        refine (norm_sub_le_norm_sub_add_norm_sub _ (plane l c i n) _).trans (add_le_add le_rfl ?_)
        rw [norm_sub_rev]
        refine (hrel n i).trans ?_
        rw [mem_HX] at hn
        calc Kt * l ^ 2 * hN n ≤ Kt * l ^ 2 * (2 * R) := by gcongr; linarith
          _ = Kt * 2 * (l ^ 2 * R) := by ring
          _ ≤ _ := by gcongr
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h3 := card_HX_le (r := 105 / 100 * R) (by linarith)
      have h4 : ((HX (105 / 100 * R)).card : ℝ) ≤ 7 * R ^ 2 := by nlinarith
      have h5 : ((HX (105 / 100 * R)).card : ℝ) * (Kt * 2 * (B * κ)) ≤ 7 * R ^ 2 * (Kt * 2 * (B * κ)) := by gcongr
      have := hs i
      rw [hC1]
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  clear_value T
  -- so the new lattice fits on the old net
  have hsz : ∀ j, ∀ n ∈ HX (104 / 100 * R), n + E j ∈ HX (105 / 100 * R) := by
    intro j n hn
    have := add_smul_E_mem hn 1 j
    rw [one_smul] at this
    exact HX_mono (by push_cast; linarith) this
  have hgood' : GoodOn Y (θ + ω) o' (net θ x (104 / 100 * R)) (Kw * (12 * C1 + 1) * (κ * R ^ 2)) := by
    refine goodOn_of_nodes (fun n => Kw * ((T n + ∑ j, T (n + E j)) + μ n)) (fun n _ => ?_) (fun n hn => ?_) ?_
    · exact mul_nonneg hKw0.le (add_nonneg (add_nonneg (hT0 n) (Finset.sum_nonneg fun _ _ => hT0 _)) (hW.nonneg n))
    · have hs0 : 0 ≤ ∑ j, T (n + E j) := Finset.sum_nonneg fun _ _ => hT0 _
      refine hconv (θ + ω) o' ?_ n (HX_mono (by linarith) hn) (fun j => HX_mono (by linarith) (hsz j n hn)) _ (add_nonneg (hT0 n) hs0) (fun i => ?_) (fun i j => ?_)
      · rw [add_sub_cancel_left]
        exact hω.trans hl1
      · exact (hTi i n).trans (le_add_of_nonneg_right hs0)
      · refine (hTi i (n + E j)).trans ?_
        have := Finset.single_le_sum (f := fun j => T (n + E j)) (fun _ _ => hT0 _) (Finset.mem_univ j)
        have := hT0 n
        linarith
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      have a1 : ∑ n ∈ HX (104 / 100 * R), T n ≤ 3 * C1 * (κ * R ^ 2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => hT0 n).trans hTs
      have a2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∑ n ∈ HX (104 / 100 * R), T (n + E j) ≤ 3 * C1 * (κ * R ^ 2) := fun j _ =>
        (sum_succ_le hT0 j (s := 105 / 100 * R) (by linarith)).trans hTs
      have a3 := Finset.sum_le_sum a2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a3
      have a4 := hin (s := 104 / 100 * R) (by linarith)
      push_cast at a3
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hKw0.le
      linarith
  refine ⟨θ + ω, o', ?_⟩
  have hfin := htrans Y (θ + ω) o' (net θ x (104 / 100 * R)) (net (θ + ω) x r') _ (netFacts _ _ _).1 (netFacts _ _ _).1
    (cover_turn hr0 (by
      calc 2 * r' * |ω| ≤ 2 * (101 / 100 * R) * |l| := by gcongr
        _ = 202 / 100 * (|l| * R) := by ring
        _ ≤ 202 / 100 * (1 / 100) := by gcongr
        _ ≤ 1 := by norm_num) (by linarith)) hgood'
  rw [← mul_assoc] at hfin
  exact hfin

end

end E99Hoop.Lat
