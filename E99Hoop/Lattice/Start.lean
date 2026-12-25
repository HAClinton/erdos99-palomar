module

public import E99Hoop.Lattice.ConcStep

@[expose] public section

/-!
# One lattice on a clean disk: the start of the induction (first half of `LDTWO:SCALES`; Lean push HD2)

- `exists_path`: every node is `a·E j + b·E k` with `a, b ≥ 0`, along a path in a hexagon 4/3 times as large.
- `start_fit`: the lattice near the centre `x` fits at every node of the net of size `R`, with error at most `C·E·R`, where `E` is a constant times the excess on `B(x, R)`.
  This is of use as long as the excess times `R` is small. (Near this: Lemma R2 of the Factory's `logs/E-78.md`, prose: a disk with little excess for its radius is a lattice patch.)
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

theorem two_leg_mem {j k : Fin 3} (hjk : j ≠ k) {r : ℝ} {a b : ℕ} (ha : (a : ℝ) ≤ 2 * r / 3) (hb : (b : ℝ) ≤ 2 * r / 3) :
    a • E j + b • E k ∈ HX (4 / 3 * r) := by
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [mem_HX_iff]
  fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> simp only [abs_le] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem exists_path {r : ℝ} {n : G} (hn : n ∈ HX r) : ∃ (j k : Fin 3) (a b : ℕ), n = a • E j + b • E k ∧
    (∀ s ≤ a, s • E j ∈ HX (4 / 3 * r)) ∧ ∀ s ≤ b, a • E j + s • E k ∈ HX (4 / 3 * r) := by
  have key : ∀ (j k : Fin 3) (a b : ℤ), j ≠ k → 0 ≤ a → 0 ≤ b → (a : ℝ) ≤ 2 * r / 3 → (b : ℝ) ≤ 2 * r / 3 → n = a • E j + b • E k →
      ∃ (j k : Fin 3) (a b : ℕ), n = a • E j + b • E k ∧ (∀ s ≤ a, s • E j ∈ HX (4 / 3 * r)) ∧ ∀ s ≤ b, a • E j + s • E k ∈ HX (4 / 3 * r) := by
    intro j k a b hjk ha hb ha' hb' h
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [Int.cast_natCast] at ha' hb'
    have hr0 : (0 : ℝ) ≤ 2 * r / 3 := (Nat.cast_nonneg a).trans ha'
    refine ⟨j, k, a, b, by simpa using h, fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := two_leg_mem hjk (a := s) (b := 0) (r := r) (le_trans (by exact_mod_cast hs) ha') (by simpa using hr0)
      simpa using h1
    · exact two_leg_mem hjk ha' (le_trans (by exact_mod_cast hs) hb')
  obtain ⟨p, q⟩ := n
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  simp only [abs_le] at h1 h2 h3
  by_cases c1 : 0 ≤ p ∧ 0 ≤ q
  · refine key 0 1 p q (by decide) c1.1 c1.2 (by linarith [h1.2, h3.2]) (by linarith [h2.2, h3.2]) ?_
    ext <;> simp
  · by_cases c2 : p ≤ q
    · have hp : p ≤ 0 := by
        by_contra h
        exact c1 ⟨by omega, by omega⟩
      refine key 1 2 (q - p) (-p) (by decide) (by omega) (by omega) (by push_cast; linarith [h1.1, h2.2]) (by push_cast; linarith [h1.1, h3.1]) ?_
      ext <;> simp
    · have hq : q ≤ 0 := by
        by_contra h
        exact c1 ⟨by omega, by omega⟩
      refine key 0 2 (p - q) (-q) (by decide) (by omega) (by omega) (by push_cast; linarith [h1.2, h2.1]) (by push_cast; linarith [h2.1, h3.1]) ?_
      ext <;> simp

theorem smul_E_injective (j : Fin 3) (n : G) : Function.Injective fun s : ℕ => n + s • E j := by
  intro s t h
  have h1 : s • E j = t • E j := add_left_cancel h
  have h2 := hN_smul_E s j
  rw [h1, hN_smul_E] at h2
  omega

theorem sum_line_le {D : ℝ} {μ : G → ℝ} (h0 : ∀ n, 0 ≤ μ n) (j : Fin 3) (n : G) (t : ℕ) (h : ∀ s ≤ t, n + s • E j ∈ HX D) :
    ∑ s ∈ Finset.range t, μ (n + s • E j) ≤ ∑ m ∈ HX D, μ m := by
  rw [← Finset.sum_image (s := Finset.range t) (g := fun s => n + s • E j) (f := μ) (fun _ _ _ _ hab => smul_E_injective j n hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => h0 m
  intro m hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
  exact h s (Finset.mem_range.1 hs).le

theorem zt_zero (k : Fin 3) : zt 0 k = 1 := by simp [zt, ph]

/-- Along a path of two legs from the node 0 the wave changes by little. -/
theorem path_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → 1 ≤ D → ∀ (i : Fin 3) {n : G} {r : ℝ},
    n ∈ HX r → 4 / 3 * r ≤ D → ‖wv δ u i n - wv δ u i 0‖ ≤ C * D * (|δ 0| + ∑ m ∈ HX D, μ m) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  have hL0 := hL.L0
  have hZ0 := hZ.1
  refine ⟨2 * (L + 2 * Z + 1), by positivity, fun {D δ u μ} hW hD i n r hn hr => ?_⟩
  set M := ∑ m ∈ HX D, μ m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  obtain ⟨j, k, a, b, rfl, ha, hb⟩ := exists_path hn
  have ha1 : ∀ s ≤ a, 0 + s • E j ∈ HX D := fun s hs => by rw [zero_add]; exact HX_mono hr (ha s hs)
  have hb1 : ∀ s ≤ b, a • E j + s • E k ∈ HX D := fun s hs => HX_mono hr (hb s hs)
  have aD : (a : ℝ) ≤ D := by
    have h1 := ha1 a le_rfl
    rw [zero_add, mem_HX, hN_smul_E] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have bD : (b : ℝ) ≤ D := by
    have h1 := hN_add (a • E j + b • E k) (-(a • E j))
    rw [hN_neg, add_neg_cancel_comm, hN_smul_E, hN_smul_E] at h1
    have h2 := mem_HX.1 (hb1 b le_rfl)
    have h3 := mem_HX.1 (ha1 a le_rfl)
    rw [zero_add, hN_smul_E] at h3
    have h4 : ((2 * b : ℤ) : ℝ) ≤ hN (a • E j + b • E k) + ((2 * a : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 h4
    linarith
  set g : ℝ → ℂ := fun d => zt d (i - k) ^ b * (chi d : ℂ) with hg
  have sg : Sy g 1 (L + b * Z) := by
    have := hL.mulLip (f := fun d => zt d (i - k) ^ b) (A := 1) (F := b * Z) (fun d => by rw [norm_pow, norm_zt, one_pow]) (pow_zt_lip hZ _ _)
    simpa using this
  have s1 := V_steps hW hZ i k (a • E j) b hb1 hL
  have s2 := V_steps hW hZ i j 0 a ha1 sg
  rw [zero_add] at s2
  have aZ : (a : ℝ) * Z ≤ D * Z := by gcongr
  have bZ : (b : ℝ) * Z ≤ D * Z := by gcongr
  have LD : L + 1 ≤ (L + 1) * D := le_mul_of_one_le_right (by positivity) hD
  have b1 : ∑ s ∈ Finset.range b, (L + b * Z * 1 + 1) * μ (a • E j + s • E k) ≤ (L + 2 * Z + 1) * D * M := by
    rw [← Finset.mul_sum]
    refine mul_le_mul ?_ (sum_line_le hW.nonneg k _ b hb1) (Finset.sum_nonneg fun _ _ => hW.nonneg _) (by positivity)
    nlinarith
  have b2 : ∑ s ∈ Finset.range a, (L + b * Z + a * Z * 1 + 1) * μ (0 + s • E j) ≤ (L + 2 * Z + 1) * D * M := by
    rw [← Finset.mul_sum]
    refine mul_le_mul ?_ (sum_line_le hW.nonneg j _ a ha1) (Finset.sum_nonneg fun _ _ => hW.nonneg _) (by positivity)
    nlinarith
  have s3 : ‖V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0‖ ≤ 2 * D * Z * |δ 0| := by
    have e1 : V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0 =
        ((zt (δ 0) (i - j) ^ a - 1) * zt (δ 0) (i - k) ^ b + (zt (δ 0) (i - k) ^ b - 1)) * wv δ u i 0 := by
      simp only [V, wv, hg]
      ring
    have h1 : ∀ (l : Fin 3) (t : ℕ), ‖zt (δ 0) l ^ t - 1‖ ≤ t * Z * |δ 0| := fun l t => by
      have := pow_zt_lip hZ l t (δ 0) 0
      rwa [zt_zero, one_pow, sub_zero] at this
    have h2 : ‖wv δ u i 0‖ ≤ 1 := by
      rw [wv, norm_mul, hW.unit, mul_one]
      exact hL.bd _
    rw [e1, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_pow, norm_zt, one_pow, mul_one]
    have c1 := (h1 (i - j) a).trans (mul_le_mul_of_nonneg_right aZ (abs_nonneg _))
    have c2 := (h1 (i - k) b).trans (mul_le_mul_of_nonneg_right bZ (abs_nonneg _))
    linarith
  have e2 : wv δ u i (a • E j + b • E k) - wv δ u i 0 = (V δ u i (fun d => (chi d : ℂ)) (a • E j + b • E k) - V δ u i g (a • E j)) +
      ((V δ u i g (a • E j) - V δ u i (fun d => zt d (i - j) ^ a * g d) 0) + (V δ u i (fun d => zt d (i - j) ^ a * g d) 0 - wv δ u i 0)) := by
    rw [V_chi]
    ring
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add (s1.trans b1) ((norm_add_le _ _).trans (add_le_add (s2.trans b2) s3))).trans ?_)
  have c1 : 0 ≤ (L + Z + 1) * D * |δ 0| := by positivity
  have c2 : 0 ≤ D * |δ 0| * Z := by positivity
  have c3 : 0 ≤ D * |δ 0| * (L + 1) := by positivity
  linarith

theorem rel_self (θ : ℝ) (o : ℝ²) (i : Fin 3) (z : ℝ²) : rel θ o θ o i z = 1 := by simp [rel]

theorem nd_zero (θ : ℝ) (x : ℝ²) : nd θ x 0 = x := by simp [nd]

set_option maxHeartbeats 800000 in
/-- **The start:** the lattice at the centre. -/
theorem start_fit : ∃ Λ₂ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (R Q : ℝ), 1000 ≤ R → 0 ≤ Q →
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (x : ℝ²), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall x R) →
    Λ₂ * exMeet 𝒯 (Metric.closedBall x R) ≤ Q → ∃ (θ : ℝ) (o : ℝ²), GoodOn Y θ o (net θ x R) (C * (Q * R) * R ^ 2) := by
  obtain ⟨Kl, hKl, hloc⟩ := locRigid
  obtain ⟨Kw, hKw, hwav⟩ := wavesExist locRigid coverOfClean
  obtain ⟨Cs, hCs, hsum⟩ := sumLocEx
  obtain ⟨Cp, hCp, hpath⟩ := path_le
  have hKw0 : 0 < Kw := by linarith
  set C3 : ℝ := Cp * 2 * (2 * Kw + 1) + 2 * Kw with hC3
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨Kl + Kw * Cs, by positivity, 6 * (Kw * (C3 + 1)), by positivity, ?_⟩
  intro R Q hR hQ Y 𝒯 x hY hD hcl hex
  have hR0 : 0 < R := by linarith
  have hex0 : 0 ≤ exMeet 𝒯 (Metric.closedBall x R) := exMeet_nonneg hcl
  have s50 : Metric.closedBall x 50 ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨θ, o, hfit0⟩ := hloc Y 𝒯 x hY hD (WB.CleanOn.mono hcl s50)
  have p1 : 0 ≤ Kw * Cs * exMeet 𝒯 (Metric.closedBall x R) := by positivity
  have p2 : 0 ≤ Kl * exMeet 𝒯 (Metric.closedBall x R) := by positivity
  have h50 : Kl * exMeet 𝒯 (Metric.closedBall x 50) ≤ Q := by
    have := mul_le_mul_of_nonneg_left (WB.exMeet_mono hcl s50) (show 0 ≤ Kl by linarith)
    linarith
  have hfit1 := hfit0.mono h50
  set D := 3 / 2 * R + 3 with hDd
  have hsub : Metric.closedBall x (3 / 5 * D + 62) ⊆ Metric.closedBall x R := Metric.closedBall_subset_closedBall (by rw [hDd]; linarith)
  have hcl' := WB.CleanOn.mono hcl hsub
  obtain ⟨δ, u, μ, hW, hμ, hfit, hconv⟩ := hwav Y 𝒯 x θ o D (by rw [hDd]; linarith) hY hD hcl'
  set M := ∑ n ∈ HX D, μ n with hMd
  have hM : M ≤ Q := by
    rw [hMd, Finset.sum_congr rfl hμ, ← Finset.mul_sum]
    have h1 := hsum Y 𝒯 x θ D (by rw [hDd]; linarith) hD hcl'
    have h2 := WB.exMeet_mono hcl hsub
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCs)) hKw0.le
    linarith
  have z0 : (0 : G) ∈ HX D := zero_mem_HX (by rw [hDd]; linarith)
  have hμ0 : ∀ n ∈ HX D, μ n ≤ Q := fun n hn => (Finset.single_le_sum (fun n _ => hW.nonneg n) hn).trans hM
  obtain ⟨d0, w0⟩ := hfit 0 z0 Q hQ (by rw [nd_zero]; exact hfit1)
  have b0 : Kw * (Q + μ 0) ≤ 2 * Kw * Q := by
    have := mul_le_mul_of_nonneg_left (hμ0 0 z0) hKw0.le
    linarith
  have DR : D ≤ 2 * R := by rw [hDd]; linarith
  have hone : ∀ n ∈ HX (R + 2), ∀ i, ‖wv δ u i n - 1‖ ≤ C3 * (Q * R) := by
    intro n hn i
    have h1 := hpath hW (by rw [hDd]; linarith) i hn (by rw [hDd]; linarith)
    have h2 : Cp * D * (|δ 0| + M) ≤ Cp * (2 * R) * ((2 * Kw + 1) * Q) := by
      have : |δ 0| + M ≤ (2 * Kw + 1) * Q := by linarith [d0.trans b0]
      have : 0 ≤ |δ 0| + M := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun n _ => hW.nonneg n)
      gcongr
    have h3 : 2 * Kw * Q ≤ 2 * Kw * (Q * R) := by
      have : Q ≤ Q * R := le_mul_of_one_le_right hQ (by linarith)
      gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (wv δ u i 0) _).trans ((add_le_add (h1.trans h2) (((w0 i).trans b0).trans h3)).trans (le_of_eq ?_))
    rw [hC3]
    ring
  have hQR : 0 ≤ Q * R := by positivity
  refine ⟨θ, o, goodOn_of_nodes (fun _ => Kw * ((C3 + 1) * (Q * R))) (fun n _ => by positivity) (fun n hn => ?_) ?_⟩
  · have hn2 : ∀ j, n + E j ∈ HX (R + 2) := fun j => by
      have := add_smul_E_mem hn 1 j
      rw [one_smul] at this
      exact HX_mono (by push_cast; linarith) this
    have h1 := hconv θ o (by rw [sub_self, abs_zero]; norm_num) n (HX_mono (by rw [hDd]; linarith) hn)
      (fun j => HX_mono (by rw [hDd]; linarith) (hn2 j)) (C3 * (Q * R)) (by positivity)
      (fun i => by rw [rel_self]; exact hone n (HX_mono (by linarith) hn) i) (fun i j => by rw [rel_self]; exact hone _ (hn2 j) i)
    refine h1.mono (mul_le_mul_of_nonneg_left ?_ hKw0.le)
    have h2 := hμ0 n (HX_mono (by rw [hDd]; linarith) hn)
    have : Q ≤ Q * R := le_mul_of_one_le_right hQ (by linarith)
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc ((HX R).card : ℝ) * (Kw * ((C3 + 1) * (Q * R))) ≤ 6 * R ^ 2 * (Kw * ((C3 + 1) * (Q * R))) :=
          mul_le_mul_of_nonneg_right (card_HX_le (by linarith)) (by positivity)
      _ = _ := by ring

end

end E99Hoop.Lat
