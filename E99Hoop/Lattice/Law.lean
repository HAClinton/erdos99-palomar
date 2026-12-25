module

public import E99Hoop.Lattice.Average
public import E99Hoop.Lattice.Symbol

@[expose] public section

/-!
# One lattice on a clean disk: the law of the waves and their averages (`LDTWO:LAW`, `LDTWO:MEANS`; Lean push HD2)

For waves that obey the local law (`WaveData`), `V δ u i g n = g(δ n)·u i n`, `W = KK m` applied to the cut-off waves `wv`, `M` the sum of the errors `μ` over `HX D`:
- `V_steps`: along `t` steps `E j` the function `V g` is multiplied by `zt^t`, up to the errors on the way.
- `L1_KK_sub`: `W i - fm·wv i` has sum of absolute values at most `C m² M` (the second half of `LDTWO:MEANS`).
- `L1_law`: `wv i` changes along `E i` by a second difference across `E i`, up to `C M` (`LDTWO:LAW`).
- `L1_W_step`: `W i` changes along `E i` by at most `C (r²/m² + M)` in all (the first half of `LDTWO:MEANS`).
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- A symbol: bounded by `B`, Lipschitz with `L`, zero where the cut-off is. -/
structure Sy (g : ℝ → ℂ) (B L : ℝ) : Prop where
  bd : ∀ δ, ‖g δ‖ ≤ B
  lip : ∀ δ δ', ‖g δ - g δ'‖ ≤ L * |δ - δ'|
  van : ∀ δ, chi δ = 0 → g δ = 0

theorem Sy.B0 {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) : 0 ≤ B := (norm_nonneg _).trans (h.bd 0)

theorem Sy.L0 {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) : 0 ≤ L := by
  have := (norm_nonneg _).trans (h.lip 1 0)
  simpa using this

/-- The Lipschitz bound of the factors `zt`. -/
def LipZ (Z : ℝ) : Prop := 0 ≤ Z ∧ ∀ (δ δ' : ℝ) (k : Fin 3), ‖zt δ k - zt δ' k‖ ≤ Z * |δ - δ'|

theorem Sy.mulLip {g f : ℝ → ℂ} {B L A F : ℝ} (h : Sy g B L) (hA : ∀ δ, ‖f δ‖ ≤ A) (hF : ∀ δ δ', ‖f δ - f δ'‖ ≤ F * |δ - δ'|) :
    Sy (fun δ => f δ * g δ) (A * B) (A * L + F * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨fun δ => ?_, fun δ δ' => ?_, fun δ hδ => by rw [h.van δ hδ, mul_zero]⟩
  · rw [norm_mul]
    exact mul_le_mul (hA δ) (h.bd δ) (norm_nonneg _) hA0
  · have e : f δ * g δ - f δ' * g δ' = f δ * (g δ - g δ') + (f δ - f δ') * g δ' := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hA δ) (h.lip δ δ') (norm_nonneg _) hA0
    have h2 := mul_le_mul (hF δ δ') (h.bd δ') (norm_nonneg _) ((norm_nonneg _).trans (hF δ δ'))
    linarith

theorem Sy.mulZt {Z : ℝ} (hZ : LipZ Z) {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) (k : Fin 3) : Sy (fun δ => zt δ k * g δ) B (L + Z * B) := by
  have := h.mulLip (f := fun δ => zt δ k) (A := 1) (F := Z) (fun δ => (norm_zt δ k).le) (fun δ δ' => hZ.2 δ δ' k)
  rwa [one_mul, one_mul] at this

theorem pow_zt_lip {Z : ℝ} (hZ : LipZ Z) (k : Fin 3) (t : ℕ) (δ δ' : ℝ) : ‖zt δ k ^ t - zt δ' k ^ t‖ ≤ t * Z * |δ - δ'| := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : zt δ k ^ (t + 1) - zt δ' k ^ (t + 1) = (zt δ k ^ t - zt δ' k ^ t) * zt δ k + zt δ' k ^ t * (zt δ k - zt δ' k) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_zt, norm_zt, one_pow, mul_one, one_mul]
    have := hZ.2 δ δ' k
    push_cast
    linarith

theorem geo_norm_le {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [geo, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖∑ t ∈ Finset.range m, zt δ k ^ t‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_zt]
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * m := by gcongr
    _ = 1 := by field_simp

theorem geo_lip {Z : ℝ} (hZ : LipZ Z) {m : ℕ} (hm : 1 ≤ m) (k : Fin 3) (δ δ' : ℝ) : ‖geo m δ k - geo m δ' k‖ ≤ m * Z * |δ - δ'| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ0 := hZ.1
  rw [geo, geo, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖∑ t ∈ Finset.range m, (zt δ k ^ t - zt δ' k ^ t)‖ ≤ m * (m * Z * |δ - δ'|) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ t ∈ Finset.range m, ‖zt δ k ^ t - zt δ' k ^ t‖ ≤ m * Z * |δ - δ'| := by
      intro t ht
      have ht' : (t : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 ht).le
      refine (pow_zt_lip hZ k t δ δ').trans ?_
      gcongr
    refine (Finset.sum_le_sum this).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * (m * Z * |δ - δ'|)) := by gcongr
    _ = _ := by field_simp

theorem Sy.mulGeo {Z : ℝ} (hZ : LipZ Z) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} {L : ℝ} (h : Sy g 1 L) (k : Fin 3) :
    Sy (fun δ => geo m δ k * g δ) 1 (L + m * Z) := by
  have := h.mulLip (f := fun δ => geo m δ k) (A := 1) (F := m * Z) (fun δ => geo_norm_le hm δ k) (geo_lip hZ hm k)
  rwa [one_mul, one_mul, mul_one] at this

/-- The function `g(δ n)·u i n`. -/
def V (δ : G → ℝ) (u : Fin 3 → G → ℂ) (i : Fin 3) (g : ℝ → ℂ) : G → ℂ := fun n => g (δ n) * u i n

variable {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}

theorem V_step (hW : WaveData D δ u μ) {g : ℝ → ℂ} {B L : ℝ} (hg : Sy g B L) (i j : Fin 3) {n : G} (hn : n ∈ HX D) (hn' : n + E j ∈ HX D) :
    ‖V δ u i g (n + E j) - V δ u i (fun d => zt d (i - j) * g d) n‖ ≤ (L + B) * μ n := by
  have hμ := hW.nonneg n
  have hB := hg.B0
  have hL := hg.L0
  simp only [V]
  rcases hW.step n hn j hn' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hg.van _ h1, hg.van _ h2]
    simp
    positivity
  · have e : g (δ (n + E j)) * u i (n + E j) - zt (δ n) (i - j) * g (δ n) * u i n =
        (g (δ (n + E j)) - g (δ n)) * u i (n + E j) + g (δ n) * (u i (n + E j) - zt (δ n) (i - j) * u i n) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hW.unit, mul_one, add_mul]
    refine add_le_add ((hg.lip _ _).trans (mul_le_mul_of_nonneg_left h1 hL)) ?_
    exact mul_le_mul (hg.bd _) (h2 i) (norm_nonneg _) hB

theorem V_steps (hW : WaveData D δ u μ) {Z : ℝ} (hZ : LipZ Z) (i j : Fin 3) (n : G) (t : ℕ) (hn : ∀ s ≤ t, n + s • E j ∈ HX D) :
    ∀ {g : ℝ → ℂ} {B L : ℝ}, Sy g B L →
      ‖V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n‖ ≤ ∑ s ∈ Finset.range t, (L + t * Z * B + B) * μ (n + s • E j) := by
  induction t with
  | zero => intro g B L _; simp [V]
  | succ t ih =>
    intro g B L hg
    have h1 := V_step hW hg i j (hn t (Nat.le_succ t)) (by
      have := hn (t + 1) le_rfl
      rwa [succ_nsmul, ← add_assoc] at this)
    have h2 := ih (fun s hs => hn s (hs.trans (Nat.le_succ t))) (hg.mulZt hZ (i - j))
    have hB := hg.B0
    have hL := hg.L0
    have hZ0 := hZ.1
    have e1 : n + (t + 1) • E j = n + t • E j + E j := by rw [succ_nsmul, ← add_assoc]
    have e2 : (fun d => zt d (i - j) ^ (t + 1) * g d) = fun d => zt d (i - j) ^ t * (zt d (i - j) * g d) := by
      funext d
      ring
    rw [e1, e2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V δ u i (fun d => zt d (i - j) * g d) (n + t • E j)) _).trans ?_
    rw [Finset.sum_range_succ, add_comm]
    have c1 : (L + Z * B + t * Z * B + B) = (L + ((t + 1 : ℕ) : ℝ) * Z * B + B) := by push_cast; ring
    rw [c1] at h2
    refine add_le_add h2 (h1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg _)
    have : 0 ≤ ((t + 1 : ℕ) : ℝ) * Z * B := by positivity
    linarith

theorem sum_mu_le (hW : WaveData D δ u μ) (j : Fin 3) (s : ℕ) {r : ℝ} (h : r + 2 * s ≤ D) : ∑ n ∈ HX r, μ (n + s • E j) ≤ ∑ n ∈ HX D, μ n :=
  sum_shift_E hW.nonneg s j h

/-- One average. -/
theorem L1_avg (hW : WaveData D δ u μ) {Z : ℝ} (hZ : LipZ Z) (i j : Fin 3) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} {L r e : ℝ} (hg : Sy g 1 L)
    (hr : r + 2 * m ≤ D) {ψ : G → ℂ} (hψ : L1 (ψ - V δ u i g) (r + 2 * m) ≤ e) :
    L1 (act (avg m j) ψ - V δ u i (fun d => geo m d (i - j) * g d)) r ≤ e + m * (L + m * Z + 1) * ∑ n ∈ HX D, μ n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := hg.L0
  have hZ0 := hZ.1
  refine (L1_tri _ (act (avg m j) (V δ u i g)) _ _).trans (add_le_add ?_ ?_)
  · rw [← act_sub_right]
    exact (L1_act_avg hm _ _ _).trans hψ
  · set c := L + m * Z + 1 with hc
    have hc0 : 0 ≤ c := by positivity
    have key : ∀ n ∈ HX r, ‖(act (avg m j) (V δ u i g) - V δ u i (fun d => geo m d (i - j) * g d)) n‖ ≤
        ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
      intro n hn
      have hin : ∀ s ≤ m, n + s • E j ∈ HX D := fun s hs => by
        have hs' : (s : ℝ) ≤ m := by exact_mod_cast hs
        exact HX_mono (by linarith) (add_smul_E_mem hn s j)
      have e1 : (act (avg m j) (V δ u i g) - V δ u i (fun d => geo m d (i - j) * g d)) n =
          (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, (V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n) := by
        rw [Pi.sub_apply, act_avg, Finset.sum_sub_distrib, mul_sub]
        congr 1
        simp only [V, geo]
        rw [mul_assoc, mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e1, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h1 : ‖∑ t ∈ Finset.range m, (V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n)‖ ≤
          m * ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
        refine (norm_sum_le _ _).trans ?_
        have h2 : ∀ t ∈ Finset.range m, ‖V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n‖ ≤
            ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
          intro t ht
          have ht' : t ≤ m := (Finset.mem_range.1 ht).le
          have ht'' : (t : ℝ) ≤ m := by exact_mod_cast ht'
          refine (V_steps hW hZ i j n t (fun s hs => hin s (hs.trans ht')) hg).trans ?_
          refine (Finset.sum_le_sum (g := fun s => c * μ (n + s • E j)) fun s _ => ?_).trans ?_
          · refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg _)
            rw [hc]
            have : (t : ℝ) * Z ≤ m * Z := by gcongr
            linarith
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht') fun s _ _ => mul_nonneg hc0 (hW.nonneg _)
        refine (Finset.sum_le_sum h2).trans ?_
        simp
      calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * ∑ s ∈ Finset.range m, c * μ (n + s • E j)) := by gcongr
        _ = _ := by field_simp
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_comm]
    have h3 : ∀ s ∈ Finset.range m, ∑ n ∈ HX r, c * μ (n + s • E j) ≤ c * ∑ n ∈ HX D, μ n := by
      intro s hs
      have hs' : (s : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hs).le
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_mu_le hW j s (by linarith)) hc0
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- The cut-off as a symbol. -/
theorem sy_chi : ∃ L, Sy (fun d => (chi d : ℂ)) 1 L := by
  obtain ⟨K, hK⟩ := exists_lipschitz_chi
  refine ⟨K, fun d => ?_, fun d d' => ?_, fun d h => by rw [h, Complex.ofReal_zero]⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg d)]
    exact chi_le_one d
  · rw [← Complex.ofReal_sub, Complex.norm_real]
    have := hK.dist_le_mul d d'
    rwa [Real.dist_eq, Real.dist_eq] at this

theorem V_chi (i : Fin 3) : V δ u i (fun d => (chi d : ℂ)) = wv δ u i := rfl

/-- **The double mean of the waves** is `fm` times the waves, up to `C m² M`. -/
theorem L1_KK_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → ∀ (i : Fin 3) (m : ℕ) (r : ℝ), 1 ≤ m →
    r + 12 * m ≤ D → L1 (act (KK m) (wv δ u i) - fun n => fm m (δ n) * wv δ u i n) r ≤ C * m ^ 2 * ∑ n ∈ HX D, μ n := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  have hL0 := hL.L0
  have hZ0 := hZ.1
  refine ⟨6 * (L + 6 * Z + 1), by positivity, fun {D δ u μ} hW i m r hm hr => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have s0 := hL
  have s1 := s0.mulGeo hZ hm (i - 2)
  have s2 := s1.mulGeo hZ hm (i - 1)
  have s3 := s2.mulGeo hZ hm (i - 0)
  have s4 := s3.mulGeo hZ hm (i - 2)
  have s5 := s4.mulGeo hZ hm (i - 1)
  have h0 : L1 (wv δ u i - V δ u i (fun d => (chi d : ℂ))) (r + 2 * m + 2 * m + 2 * m + 2 * m + 2 * m + 2 * m) ≤ 0 := by
    rw [V_chi, sub_self, L1]
    simp
  have h1 := L1_avg hW hZ i 2 hm s0 (by linarith) h0
  have h2 := L1_avg hW hZ i 1 hm s1 (by linarith) h1
  have h3 := L1_avg hW hZ i 0 hm s2 (by linarith) h2
  have h4 := L1_avg hW hZ i 2 hm s3 (by linarith) h3
  have h5 := L1_avg hW hZ i 1 hm s4 (by linarith) h4
  have h6 := L1_avg hW hZ i 0 hm s5 (by linarith) h5
  have e : V δ u i (fun d => geo m d (i - 0) * (geo m d (i - 1) * (geo m d (i - 2) * (geo m d (i - 0) * (geo m d (i - 1) *
      (geo m d (i - 2) * (chi d : ℂ))))))) = fun n => fm m (δ n) * wv δ u i n := by
    funext n
    simp only [V, wv, fm]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, sub_zero, sub_self] <;> ring
  rw [act_KK]
  rw [e] at h6
  refine h6.trans ?_
  have g1 : ∀ k : ℝ, 0 ≤ k → k ≤ 5 → m * (L + k * (m * Z) + m * Z + 1) * M ≤ (L + 6 * Z + 1) * m ^ 2 * M := by
    intro k hk0 hk
    refine mul_le_mul_of_nonneg_right ?_ hM0
    have a1 : L ≤ L * m := le_mul_of_one_le_right hL0 hm'
    have a2 : k * (m * Z) ≤ 5 * (m * Z) := by gcongr
    calc (m : ℝ) * (L + k * (m * Z) + m * Z + 1) ≤ m * (L * m + 5 * (m * Z) + m * Z + m) := by gcongr
      _ = (L + 6 * Z + 1) * m ^ 2 := by ring
  have k0 := g1 0 le_rfl (by norm_num)
  have k1 := g1 1 (by norm_num) (by norm_num)
  have k2 := g1 2 (by norm_num) (by norm_num)
  have k3 := g1 3 (by norm_num) (by norm_num)
  have k4 := g1 4 (by norm_num) (by norm_num)
  have k5 := g1 5 (by norm_num) le_rfl
  ring_nf at k0 k1 k2 k3 k4 k5 ⊢
  linarith

theorem L1_X (hW : WaveData D δ u μ) (i j : Fin 3) {g : ℝ → ℂ} {B L r e : ℝ} (hg : Sy g B L) (hr : r + 2 ≤ D) {ψ : G → ℂ}
    (hψ : L1 (ψ - V δ u i g) (r + 2) ≤ e) :
    L1 (act (X j) ψ - V δ u i (fun d => zt d (i - j) * g d)) r ≤ e + (L + B) * ∑ n ∈ HX D, μ n := by
  have hB := hg.B0
  have hL := hg.L0
  refine (L1_tri _ (act (X j) (V δ u i g)) _ _).trans (add_le_add ?_ ?_)
  · rw [← act_sub_right]
    refine le_trans ?_ hψ
    rw [L1, L1]
    simp only [act_X]
    have := sum_shift_E (f := fun n => ‖(ψ - V δ u i g) n‖) (fun _ => norm_nonneg _) 1 j (r' := r) (r := r + 2) (by norm_num)
    simpa only [one_smul] using this
  · rw [L1, Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun n => (L + B) * μ n) fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => mul_nonneg (by linarith) (hW.nonneg n))
    rw [Pi.sub_apply, act_X]
    have h1 := add_smul_E_mem hn 1 j
    rw [one_smul, Nat.cast_one, mul_one] at h1
    exact V_step hW hg i j (HX_mono (by linarith) hn) (HX_mono hr h1)

theorem Sy.diff {Z : ℝ} (hZ : LipZ Z) {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) (k l : Fin 3) :
    Sy (fun δ => (zt δ k - zt δ l) * g δ) (2 * B) (2 * L + 2 * Z * B) := by
  refine h.mulLip (f := fun δ => zt δ k - zt δ l) (A := 2) (F := 2 * Z) (fun δ => ?_) (fun δ δ' => ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_zt, norm_zt]
    norm_num
  · have e : zt δ k - zt δ l - (zt δ' k - zt δ' l) = (zt δ k - zt δ' k) - (zt δ l - zt δ' l) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hZ.2 δ δ' k, hZ.2 δ δ' l]

theorem L1_XX (hW : WaveData D δ u μ) (i j k : Fin 3) {g : ℝ → ℂ} {B L r e : ℝ} (hg : Sy g B L) (hr : r + 2 ≤ D) {ψ : G → ℂ}
    (hψ : L1 (ψ - V δ u i g) (r + 2) ≤ e) :
    L1 (act (X j - X k) ψ - V δ u i (fun d => (zt d (i - j) - zt d (i - k)) * g d)) r ≤ 2 * e + 2 * (L + B) * ∑ n ∈ HX D, μ n := by
  have h1 := L1_X hW i j hg hr hψ
  have h2 := L1_X hW i k hg hr hψ
  have e1 : act (X j - X k) ψ - V δ u i (fun d => (zt d (i - j) - zt d (i - k)) * g d) =
      (act (X j) ψ - V δ u i (fun d => zt d (i - j) * g d)) - (act (X k) ψ - V δ u i (fun d => zt d (i - k) * g d)) := by
    funext n
    simp only [Pi.sub_apply, act_sub, V]
    ring
  rw [e1]
  refine (L1_sub _ _ _).trans ?_
  linarith

/-- **The law**, with the second-order term: along `E i` the wave `wv i` changes by a second difference of a bounded function, up to `C M`. -/
theorem L1_law : ∃ C : ℝ, 0 ≤ C ∧ ∃ g : ℝ → ℂ, (∀ d, ‖g d‖ ≤ C) ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ →
    ∀ (i : Fin 3) (r : ℝ), r + 4 ≤ D →
    L1 (act (X i) (wv δ u i) - wv δ u i - act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g)) r ≤ C * ∑ n ∈ HX D, μ n := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  obtain ⟨g, C, g1, g2, g3, g4⟩ := lawSymbol
  have hg : Sy g C C := ⟨g1, g2, g3⟩
  have hL0 := hL.L0
  have hZ0 := hZ.1
  have hC := hg.B0
  refine ⟨(L + 1) + 2 * (2 * (C + C)) + 2 * (2 * C + 2 * Z * C + 2 * C) + C, by positivity, g, fun d => (g1 d).trans (by nlinarith [mul_nonneg hZ0 hC]), ?_⟩
  intro D δ u μ hW i r hr
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have a0 : L1 (wv δ u i - V δ u i (fun d => (chi d : ℂ))) (r + 2) ≤ 0 := by
    rw [V_chi, sub_self, L1]
    simp
  have a1 := L1_X hW i i hL (by linarith) a0
  have b0 : L1 (V δ u i g - V δ u i g) (r + 2 + 2) ≤ 0 := by
    rw [sub_self, L1]
    simp
  have b1 := L1_XX hW i (i + 1) (i + 2) hg (by linarith) b0
  have b2 := L1_XX hW i (i + 1) (i + 2) (hg.diff hZ (i - (i + 1)) (i - (i + 2))) (by linarith) b1
  rw [← act_mul, ← sq] at b2
  have e : act (X i) (wv δ u i) - wv δ u i - act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g) =
      (act (X i) (wv δ u i) - V δ u i (fun d => zt d (i - i) * (chi d : ℂ))) -
      (act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g) -
        V δ u i (fun d => (zt d (i - (i + 1)) - zt d (i - (i + 2))) * ((zt d (i - (i + 1)) - zt d (i - (i + 2))) * g d))) := by
    funext n
    have h4 := g4 (δ n)
    have c1 : i - (i + 1) = 2 := by fin_cases i <;> rfl
    have c2 : i - (i + 2) = 1 := by fin_cases i <;> rfl
    simp only [Pi.sub_apply, V, wv, c1, c2, sub_self]
    linear_combination u i n * h4
  rw [e]
  refine (L1_sub _ _ _).trans ((add_le_add a1 b2).trans ?_)
  have := mul_nonneg hC hM0
  ring_nf
  linarith

/-- **The averaged waves hardly change along their own direction.** -/
theorem L1_W_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → ∀ (i : Fin 3) (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    r + 12 * m + 4 ≤ D →
    L1 (act (X i) (act (KK m) (wv δ u i)) - act (KK m) (wv δ u i)) r ≤ C * (r ^ 2 / m ^ 2 + ∑ n ∈ HX D, μ n) := by
  obtain ⟨C, hC, g, hg, h⟩ := L1_law
  refine ⟨96 * C + C, by positivity, fun {D δ u μ} hW i m r hm hr1 hr => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  set P := (X (i + 1) - X (i + 2)) ^ 2 with hP
  have h1 := h hW i (r + 12 * m) hr
  set err := act (X i) (wv δ u i) - wv δ u i - act P (V δ u i g) with herr
  have e : act (X i) (act (KK m) (wv δ u i)) - act (KK m) (wv δ u i) = act (P * KK m) (V δ u i g) + act (KK m) err := by
    rw [herr, act_sub_right, act_sub_right, ← act_mul, ← act_mul, ← act_mul, mul_comm (KK m) (X i), mul_comm (KK m) P]
    abel
  rw [e]
  refine (L1_add _ _ _).trans ?_
  have h2 : L1 (act (KK m) err) r ≤ C * M := (L1_act_KK hm err r).trans h1
  have h3 : L1 (act (P * KK m) (V δ u i g)) r ≤ 6 * r ^ 2 * (16 / m ^ 2 * C) := by
    rw [L1]
    refine (Finset.sum_le_sum fun n _ => bd_law hm i (V δ u i g) C hC (fun n => ?_) n).trans ?_
    · rw [V, norm_mul, hW.unit, mul_one]
      exact hg _
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_HX_le hr1) (by positivity)
  have h4 : 6 * r ^ 2 * (16 / (m : ℝ) ^ 2 * C) = 96 * C * (r ^ 2 / m ^ 2) := by ring
  have h5 : 0 ≤ C * (r ^ 2 / m ^ 2) := by positivity
  have h6 : 0 ≤ C * M := mul_nonneg hC hM0
  calc _ ≤ 96 * C * (r ^ 2 / m ^ 2) + C * M := by linarith
    _ ≤ _ := by linarith

end

end E99Hoop.Lat
