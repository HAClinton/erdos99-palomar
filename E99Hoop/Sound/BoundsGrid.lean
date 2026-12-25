module

public import E99Hoop.Sound.BoundsWave
public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# From the nodes to all directions (push HSOUND, helper BOUNDS)

`wsum g T j t = Σ_r g(r)·‖w_r^(j)(t)‖` over the lines of a table. `wsum_between`: between two directions it is at most the greater of the end values
plus `(b - a)²/8` times a bound of `wsum g T (j + 2)`; `dotJ_ge`: the kernel's sum bounds `wsum` at a node; `grid`: a chain of nodes that passes
`nodeOK` proves the bound at every direction (the period is `π`).
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

/-- The weighted sum of the moduli of the `j`-th derivatives. -/
def wsum (g : IntWave → ℝ) (T : List IntWave) (j : ℕ) (t : ℝ) : ℝ := (T.map fun r : IntWave => g r * ‖iteratedDeriv j (wt r.toCoef) t‖).sum

theorem wsum_cons (g : IntWave → ℝ) (r : IntWave) (T : List IntWave) (j : ℕ) (t : ℝ) :
    wsum g (r :: T) j t = g r * ‖iteratedDeriv j (wt r.toCoef) t‖ + wsum g T j t := by simp [wsum]

theorem wsum_le_wsum {g h : IntWave → ℝ} {T : List IntWave} (c : ℝ) (hgh : ∀ r ∈ T, g r ≤ c * h r) (j : ℕ) (t : ℝ) :
    wsum g T j t ≤ c * wsum h T j t := by
  induction T with
  | nil => simp [wsum]
  | cons r T ih =>
    rw [wsum_cons, wsum_cons]
    have h1 := mul_le_mul_of_nonneg_right (hgh r (by simp)) (norm_nonneg (iteratedDeriv j (wt r.toCoef) t))
    have h2 := ih fun r' hr' => hgh r' (by simp [hr'])
    linarith

/-- A real function that touches the sum at `x` from below and has a second derivative. -/
theorem touch (g : IntWave → ℝ) (T : List IntWave) (hg : ∀ r ∈ T, 0 ≤ g r) (j : ℕ) (x : ℝ) : ∃ G G1 G2 : ℝ → ℝ, (∀ I : Set ℝ, Path2 I G G1 G2) ∧
    G x = wsum g T j x ∧ (∀ t : ℝ, G t ≤ wsum g T j t) ∧ ∀ t : ℝ, -wsum g T (j + 2) t ≤ G2 t := by
  induction T with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Path2.const 0, by simp [wsum], by simp [wsum], by simp [wsum]⟩
  | cons r T ih =>
    obtain ⟨G, G1, G2, h1, h2, h3, h4⟩ := ih fun r' hr' => hg r' (by simp [hr'])
    have hr := hg r (by simp)
    obtain ⟨u, hu, hux⟩ : ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (u * iteratedDeriv j (wt r.toCoef) x).re = ‖iteratedDeriv j (wt r.toCoef) x‖ := by
      generalize iteratedDeriv j (wt r.toCoef) x = z
      by_cases hz : z = 0
      · exact ⟨0, by simp, by simp [hz]⟩
      · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
        refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
        · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
        · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re]
          field_simp
    have hb : ∀ (i : ℕ) (t : ℝ), |(u * iteratedDeriv i (wt r.toCoef) t).re| ≤ ‖iteratedDeriv i (wt r.toCoef) t‖ := fun i t => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hu
    have hd : ∀ (i : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => g r * (u * iteratedDeriv i (wt r.toCoef) t).re)
        (g r * (u * iteratedDeriv (i + 1) (wt r.toCoef) t).re) t := fun i t =>
      (hasDerivAt_re ((hasDerivAt_wt r.toCoef i t).const_mul u)).const_mul (g r)
    refine ⟨fun t => g r * (u * iteratedDeriv j (wt r.toCoef) t).re + G t, fun t => g r * (u * iteratedDeriv (j + 1) (wt r.toCoef) t).re + G1 t,
      fun t => g r * (u * iteratedDeriv (j + 2) (wt r.toCoef) t).re + G2 t, fun I => ?_, ?_, fun t => ?_, fun t => ?_⟩
    · exact Path2.add ⟨fun s _ => hd j s, fun s _ => hd (j + 1) s⟩ (h1 I)
    · simp only [wsum_cons, hux, h2]
    · rw [wsum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb j t)) hr) (h3 t)
    · rw [wsum_cons, neg_add]
      refine add_le_add ?_ (h4 t)
      have h5 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hb (j + 2) t)) hr
      linarith

/-- **Between two nodes.** -/
theorem wsum_between {g : IntWave → ℝ} {T : List IntWave} (hg : ∀ r ∈ T, 0 ≤ g r) {j : ℕ} {M K a b x : ℝ} (hM : ∀ t : ℝ, wsum g T (j + 2) t ≤ M)
    (hab : a < b) (ha : wsum g T j a ≤ K) (hb : wsum g T j b ≤ K) (h0 : a ≤ x) (h1 : x ≤ b) : wsum g T j x ≤ K + (b - a) ^ 2 / 8 * M := by
  obtain ⟨G, G1, G2, k1, k2, k3, k4⟩ := touch g T hg j x
  have hM0 : 0 ≤ M := le_trans (List.sum_nonneg fun y hy => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (hg r hr) (norm_nonneg _)) (hM 0)
  have hc : ContinuousOn G (Set.Icc a b) := fun s _ => ((k1 Set.univ).d1 s trivial).continuousAt.continuousWithinAt
  have h2 := (k1 (Set.Ioo a b)).le_interp hab hc (M := M) (fun s _ => (neg_le_neg (hM s)).trans (k4 s)) x h0 h1
  have h3 : ((b - x) * G a + (x - a) * G b) / (b - a) ≤ K := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [(k3 a).trans ha, (k3 b).trans hb]
  have h4 : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg ((x - a) - (b - x))]
  rw [← k2]
  nlinarith

/- ### The period -/

theorem norm_iter_add_pi (w : WaveCoef) (j : ℕ) (t : ℝ) : ‖iteratedDeriv j (wt w) (t + π)‖ = ‖iteratedDeriv j (wt w) t‖ := by
  have h1 : (fun x : ℝ => wt w (x + π)) = fun x : ℝ => -wt w x := by
    funext x
    have : e (x + π) = -e x := by apply ext2 <;> simp
    rw [wt, wt, this, WaveCoef.W_neg]
  have h2 := congrFun (iteratedDeriv_comp_add_const j (wt w) π) t
  rw [h1, iteratedDeriv_fun_neg] at h2
  rw [← h2, norm_neg]

theorem wsum_periodic (g : IntWave → ℝ) (T : List IntWave) (j : ℕ) : Function.Periodic (wsum g T j) π := by
  intro t
  simp only [wsum, norm_iter_add_pi]

/- ### The kernel's sum -/

/-- `W` bounds the weights in units of `2^-24`. -/
theorem dotJ_ge {N : Node} {t : ℝ} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {g : IntWave → ℝ} (W : IntWave → ℕ) (j : ℕ)
    (hj : j ≤ 4) (T : List IntWave) (hT : ∀ r ∈ T, RowOK r) (hP : ∀ r ∈ T, PolSize r.toCoef t) (hW : ∀ r ∈ T, g r * 2 ^ 24 ≤ (W r : ℝ)) :
    wsum g T j t * 2 ^ 64 ≤ (dotJ j (T.map W) (T.map (waveJ N)) : ℝ) := by
  induction T with
  | nil => simp [wsum, dotJ]
  | cons r T ih =>
    have h1 := ih (fun r' h => hT r' (by simp [h])) (fun r' h => hP r' (by simp [h])) fun r' h => hW r' (by simp [h])
    have h2 := waveJ_le hN hs0 (hT r (by simp)) (hP r (by simp)) j hj
    have h3 := hW r (by simp)
    have e1 : dotJ j ((r :: T).map W) ((r :: T).map (waveJ N)) = W r * (waveJ N r).get j + dotJ j (T.map W) (T.map (waveJ N)) := rfl
    rw [e1, wsum_cons]
    push_cast
    have h4 := mul_le_mul h3 h2 (by positivity) (Nat.cast_nonneg _)
    nlinarith

/- ### Chains of nodes -/

/-- Consecutive nodes ascend by at most their `e`. -/
def chain : List (ℤ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.1 < b.1 ∧ b.1 - a.1 ≤ a.2 ∧ b.1 - a.1 ≤ b.2) && chain (b :: l)

theorem chain_cover (l : List (ℤ × ℕ)) (a : ℤ × ℕ) (h : chain (a :: l) = true) (x : ℝ) (h0 : (a.1 : ℝ) ≤ x)
    (h1 : x ≤ (((a :: l).getLast (by simp)).1 : ℝ)) (hl : l ≠ []) :
    ∃ u ∈ a :: l, ∃ v ∈ a :: l, (u.1 : ℝ) ≤ x ∧ x ≤ (v.1 : ℝ) ∧ u.1 < v.1 ∧ v.1 - u.1 ≤ u.2 ∧ v.1 - u.1 ≤ v.2 := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total x (b.1 : ℝ) with hx | hx
    · exact ⟨a, by simp, b, by simp, h0, hx, h.1.1, h.1.2.1, h.1.2.2⟩
    · rcases eq_or_ne l [] with rfl | hl'
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
        exact ⟨a, by simp, b, by simp, h0, h1, h.1.1, h.1.2.1, h.1.2.2⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := ih b h.2 hx (by rwa [List.getLast_cons_cons] at h1) hl'
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, huv⟩

/-- A list of nodes from a point `≤ 0` to a point `≥ π`. -/
def spans (ns : List (ℤ × ℕ)) : Prop :=
  chain ns = true ∧ ∃ a b l, ns = a :: b :: l ∧ a.1 ≤ 0 ∧ 3294199 ≤ ((a :: b :: l).getLast (by simp)).1 ∧ -100000 ≤ a.1 ∧
    ∀ n ∈ ns, |n.1| ≤ 4000000

/-- **All directions from the nodes**, for one key. -/
theorem grid {T : List IntWave} {keys : List Key} {ns : List (ℤ × ℕ)} (hns : spans ns) (hok : ∀ n ∈ ns, nodeOK T keys n = true)
    (hT : ∀ r ∈ T, RowOK r) (hP : ∀ r ∈ T, ∀ t : ℝ, PolSize r.toCoef t) {g : IntWave → ℝ} (hg : ∀ r ∈ T, 0 ≤ g r) (W : IntWave → ℕ)
    (hW : ∀ r ∈ T, g r * 2 ^ 24 ≤ (W r : ℝ)) {κ : Key} (hκ : κ ∈ keys) (hj : κ.j ≤ 4) (hκW : κ.W = T.map W) {M : ℝ} (hM' : M * 2 ^ 21 ≤ (κ.M : ℝ))
    (hM : ∀ t : ℝ, wsum g T (κ.j + 2) t ≤ M) (t : ℝ) : wsum g T κ.j t * 2 ^ 64 ≤ (κ.C : ℝ) := by
  have hnode : ∀ n ∈ ns, wsum g T κ.j ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * κ.M ≤ κ.C := by
    intro n hn
    have h1 := hok n hn
    simp only [nodeOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 := h3 κ hκ
    have hb : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10 := by
      obtain ⟨-, -, -, -, -, -, -, -, h5⟩ := hns
      have h6 : |((n.1 : ℤ) : ℝ)| ≤ 4000000 := by exact_mod_cast h5 n hn
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), div_le_iff₀ (by positivity)]
      exact h6.trans (by norm_num)
    have h7 := dotJ_ge (mkNode_ap n.1 hb) h2 W κ.j hj T hT (fun r hr => hP r hr _) hW
    rw [hκW] at h4
    have h8 : ((dotJ κ.j (T.map W) (T.map (waveJ (mkNode n.1))) : ℕ) : ℝ) + (n.2 : ℝ) * n.2 * κ.M ≤ κ.C := by exact_mod_cast h4
    nlinarith
  obtain ⟨hch, a, b, l, rfl, ha, hlast, -, -⟩ := hns
  obtain ⟨y, hy, hty⟩ := (wsum_periodic g T κ.j).exists_mem_Ico₀ Real.pi_pos t
  rw [hty]
  have hpi : π * 2 ^ 20 ≤ 3294199 := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have hy0 : ((a.1 : ℤ) : ℝ) ≤ y * 2 ^ 20 := by
    have h1 : ((a.1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ha
    have h2 : 0 ≤ y * 2 ^ 20 := mul_nonneg hy.1 (by positivity)
    linarith
  have hy1 : y * 2 ^ 20 ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by
    have h1 : (3294199 : ℝ) ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by exact_mod_cast hlast
    have h2 : y * 2 ^ 20 ≤ π * 2 ^ 20 := mul_le_mul_of_nonneg_right hy.2.le (by positivity)
    exact h2.trans (hpi.trans h1)
  obtain ⟨u, hu, v, hv, hux, hxv, huv, h1, h2⟩ := chain_cover (b :: l) a hch (y * 2 ^ 20) hy0 hy1 (by simp)
  have ku := hnode u hu
  have kv := hnode v hv
  have hM0 : (0 : ℝ) ≤ κ.M := Nat.cast_nonneg _
  set d : ℝ := (v.1 : ℝ) - u.1 with hd
  have hd0 : 0 < d := by
    have : (u.1 : ℝ) < v.1 := by exact_mod_cast huv
    rw [hd]; linarith
  have hdu : d ≤ u.2 := by rw [hd]; exact_mod_cast h1
  have hdv : d ≤ v.2 := by rw [hd]; exact_mod_cast h2
  have ku' : wsum g T κ.j ((u.1 : ℝ) / 2 ^ 20) ≤ (κ.C - d ^ 2 * κ.M) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdu 2) hM0
    linarith
  have kv' : wsum g T κ.j ((v.1 : ℝ) / 2 ^ 20) ≤ (κ.C - d ^ 2 * κ.M) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdv 2) hM0
    linarith
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h3 := wsum_between hg hM (a := (u.1 : ℝ) / 2 ^ 20) (b := (v.1 : ℝ) / 2 ^ 20) (x := y)
    (by rw [div_lt_div_iff_of_pos_right h20]; linarith) ku' kv' (by rw [div_le_iff₀ h20]; exact hux) (by rw [le_div_iff₀ h20]; exact hxv)
  have h4 : ((v.1 : ℝ) / 2 ^ 20 - (u.1 : ℝ) / 2 ^ 20) ^ 2 / 8 * M = d ^ 2 * (M * 2 ^ 21) / 2 ^ 64 := by
    rw [← sub_div, ← hd]
    ring
  rw [h4] at h3
  have h5 : d ^ 2 * (M * 2 ^ 21) ≤ d ^ 2 * κ.M := mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
  have h6 : wsum g T κ.j y ≤ κ.C / 2 ^ 64 := by
    refine h3.trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rwa [le_div_iff₀ (by positivity)] at h6

end

end E99Hoop.Sound.Bounds
