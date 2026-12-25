module

public import E99Hoop.Slim.S02.PBase
public import E99Hoop.Cert.ESeries
public import E99Hoop.Cert.XCorner

@[expose] public section

/-!
# The circle table as a function: the rows of `G`
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

variable {Q : Par}

/- ### Sums over the coefficients -/

theorem r_comb {F h : ℕ} (C : List ℤ) : ∀ (R : List Pr) (B : List ℕ) (d : ℕ → ℕ → ℤ), R.length = C.length → B.length = C.length →
    (∀ m < C.length, IsPack F h (R.getD m ⟨0, 0⟩).re (fun i => (B.getD m 0 : ℕ) + d m i) ∧ IsPack F h (R.getD m ⟨0, 0⟩).im (fun i => (B.getD m 0 : ℕ) - d m i)) →
    IsPack F h (comb C R) (fun i => (biasS C B : ℕ) + ∑ m ∈ Finset.range C.length, C.getD m 0 * d m i) := by
  induction C with
  | nil =>
    intro R B d _ _ _
    have e1 : comb [] R = 0 := rfl
    have e2 : biasS [] B = 0 := rfl
    rw [e1, e2]
    exact (zero_pack F h).congr fun i _ => by simp
  | cons z C ih =>
    intro R B d hR hB H
    rcases R with _ | ⟨x, R⟩
    · simp at hR
    rcases B with _ | ⟨b, B⟩
    · simp at hB
    have h0 := H 0 (Nat.succ_pos _)
    have h1 := ih R B (fun m => d (m + 1)) (by simpa using hR) (by simpa using hB) fun m hm => H (m + 1) (Nat.succ_lt_succ hm)
    have e1 : comb (z :: C) (x :: R) = (z.toNat * x.re + (-z).toNat * x.im) + comb C R := rfl
    have e2 : biasS (z :: C) (b :: B) = z.natAbs * b + biasS C B := rfl
    rw [e1, e2]
    refine (((h0.1.smul _).add (h0.2.smul _)).add h1).congr fun i _ => ?_
    rw [List.length_cons, Finset.sum_range_succ', Nat.cast_add, Nat.cast_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have t1 : (z.toNat : ℤ) + ((-z).toNat : ℤ) = (z.natAbs : ℤ) := by omega
    have t2 : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    linear_combination (b : ℤ) * t1 + d 0 i * t2

theorem r_sum (C : List ℤ) : ∀ (x : ℕ → ℝ) {E : ℝ}, (∀ m < C.length, |x m| ≤ E) →
    |∑ m ∈ Finset.range C.length, ((C.getD m 0 : ℤ) : ℝ) * x m| ≤ (((C.map Int.natAbs).sum : ℕ) : ℝ) * E := by
  induction C with
  | nil => intro x E _; simp
  | cons z C ih =>
    intro x E hx
    have h1 := ih (fun m => x (m + 1)) fun m hm => hx (m + 1) (Nat.succ_lt_succ hm)
    have h2 : |(z : ℝ) * x 0| ≤ (z.natAbs : ℝ) * E := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (hx 0 (Nat.succ_pos _)) (abs_nonneg _)
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (add_comm _ _)))

/- ### The base values -/

theorem r_per (β : ℝ) (q : ℕ) : bv (β + π / 3 * q) = bv β := by
  have e1 : cos (3 * (β + π / 3 * q)) / sin (3 * (β + π / 3 * q)) = cos (3 * β) / sin (3 * β) := by
    rw [show 3 * (β + π / 3 * q) = 3 * β + q * π by ring, cos_add_nat_mul_pi, sin_add_nat_mul_pi, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  have e2 : ∀ (z : ℝ) (c : ℕ), z = 6 * c → cos (z * (β + π / 3 * q)) = cos (z * β) ∧ sin (z * (β + π / 3 * q)) = sin (z * β) := by
    rintro _ c rfl
    rw [show 6 * (c : ℝ) * (β + π / 3 * q) = 6 * c * β + ((c * q : ℕ) : ℝ) * (2 * π) by push_cast; ring]
    exact ⟨cos_add_nat_mul_two_pi _ _, sin_add_nat_mul_two_pi _ _⟩
  have a := e2 6 1 (by norm_num)
  have b := e2 12 2 (by norm_num)
  have c := e2 18 3 (by norm_num)
  funext m
  simp only [bv, e1, a.1, a.2, b.1, b.2, c.1, c.2]

theorem r_cot {K : ℕ} (hK : 0 < K) (x : ℕ) : |cos (π * x / K) / sin (π * x / K)| ≤ K / 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have j : ∀ z : ℕ, 0 < z → 2 * z ≤ K → 2 / (K : ℝ) ≤ sin (π * z / K) := fun z h0 h1 => by
    have h0' : (1 : ℝ) ≤ z := by exact_mod_cast h0
    have h1' : 2 * (z : ℝ) ≤ K := by exact_mod_cast h1
    have h2 := Real.mul_le_sin (x := π * z / K) (by positivity) (by rw [div_le_iff₀ hK']; nlinarith [Real.pi_pos])
    refine le_trans ?_ h2
    rw [show 2 / π * (π * z / K) = 2 * z / K by have := Real.pi_pos.ne'; field_simp]
    gcongr
    linarith
  have hy := Nat.mod_lt x hK
  have ex : (x : ℝ) = K * ((x / K : ℕ) : ℝ) + ((x % K : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod x K).symm
  rw [show π * x / K = π * ((x % K : ℕ) : ℝ) / K + ((x / K : ℕ) : ℝ) * π by rw [ex]; field_simp; ring, cos_add_nat_mul_pi, sin_add_nat_mul_pi,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
  generalize x % K = y at hy
  rcases Nat.eq_zero_or_pos y with rfl | h0
  · simp only [Nat.cast_zero, mul_zero, zero_div, sin_zero, div_zero, abs_zero]
    positivity
  have hs : 2 / (K : ℝ) ≤ sin (π * y / K) := by
    by_cases h1 : 2 * y ≤ K
    · exact j y h0 h1
    · have h2 := j (K - y) (by omega) (by omega)
      rwa [Nat.cast_sub hy.le, show π * ((K : ℝ) - y) / K = π - π * y / K by field_simp, sin_pi_sub] at h2
  have hp : 0 < sin (π * y / K) := lt_of_lt_of_le (by positivity) hs
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |cos (π * y / K)| ≤ 1 := abs_cos_le_one _
    _ = K / 2 * (2 / K) := by field_simp
    _ ≤ _ := by gcongr

theorem r_bv (r i m : ℕ) : |bv (nodeB Q r i) m| ≤ 2 ^ Q.L := by
  have L1 : (1 : ℝ) ≤ 2 ^ Q.L := one_le_pow₀ (by norm_num)
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  · have h := r_cot (K := 2 ^ (Q.L + 1)) (by positivity) (r + Q.mm * i)
    have e : π * ((r + Q.mm * i : ℕ) : ℝ) / ((2 ^ (Q.L + 1) : ℕ) : ℝ) = 3 * nodeB Q r i := by
      unfold nodeB Par.nn
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ]
      push_cast
      field_simp
      ring
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    rw [Nat.cast_pow, pow_succ]
    push_cast
    ring
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · exact (abs_cos_le_one _).trans L1
  · exact (abs_sin_le_one _).trans L1
  · have : bv (nodeB Q r i) (m + 7) = 0 := rfl
    rw [this, abs_zero]
    positivity

/- ### The factor -/

theorem r_kk (w : IntWave) : 21678028 * 21678028 ≤ kk w := by
  have h : ∀ n, 21678028 ≤ Sound.Bounds.KI n := fun n => by unfold Sound.Bounds.KI; split <;> norm_num
  exact Nat.mul_le_mul (h _) (h _)

theorem r_mu (k : CP) (w : IntWave) : 0 ≤ lam w ∧ lam w ≤ 9 / 8 ∧ (mu k w : ℝ) ≤ 2 ^ k.a * lam w ∧ 2 ^ k.a * lam w ≤ mu k w + 1 := by
  have h := r_kk w
  have h0 : 0 < kk w := lt_of_lt_of_le (by norm_num) h
  have h0' : (0 : ℝ) < kk w := by exact_mod_cast h0
  have h' : (21678028 : ℝ) * 21678028 ≤ kk w := by exact_mod_cast h
  have e : 2 ^ k.a * lam w = ((2 ^ k.a * 506306251562500 : ℕ) : ℝ) / kk w := by unfold lam; push_cast; ring
  have em : mu k w = 2 ^ k.a * 506306251562500 / kk w := rfl
  rw [e, em]
  refine ⟨by unfold lam; positivity, ?_, Nat.cast_div_le, ?_⟩
  · unfold lam
    rw [div_le_iff₀ h0']
    linarith
  · rw [div_le_iff₀ h0']
    generalize 2 ^ k.a * 506306251562500 = X
    have h2 : X ≤ (X / kk w + 1) * kk w := by have := Nat.lt_div_mul_add (a := X) h0; linarith
    exact_mod_cast h2

/- ### The value -/

theorem r_real {a s T G M Λ N S μ l A B : ℝ} (ha : 0 < a) (hs : 0 < s) (hT : 0 < T) (hG : 0 < G) (hM : 2 ^ 20 ≤ M) (hΛ : 1 ≤ Λ) (e : G * T = a * s * 2 ^ 21)
    (h1 : Λ * G ≤ N * 16) (h4 : M * 32 ≤ G) (h6 : M * Λ ^ 2 * 16 ≤ s) (h7 : M * Λ * 8 ≤ a) (hS : S ≤ 2 ^ 17) (hA : |A - s * B| ≤ S * (2 * Λ ^ 2))
    (hB : |B| ≤ S * Λ) (l0 : 0 ≤ l) (l1 : l ≤ 9 / 8) (m0 : 0 ≤ μ) (m1 : μ ≤ a * l) (m2 : a * l ≤ μ + 1) :
    |l / 2 ^ 21 * B| ≤ 9 / 8 * Λ / 16 ∧ |μ * A / T - G * (l / 2 ^ 21 * B)| ≤ G / M / 16 - 1 / 2 ∧ |μ * A / T| ≤ 3 / 2 * N - 1 / 2 := by
  have M0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have L0 : 0 < Λ := by linarith
  have b : |B| ≤ 2 ^ 17 * Λ := hB.trans (by gcongr)
  have c1 : |l / 2 ^ 21 * B| ≤ 9 / 8 * Λ / 16 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc l / 2 ^ 21 * |B| ≤ 9 / 8 / 2 ^ 21 * (2 ^ 17 * Λ) := by gcongr
      _ = _ := by ring
  have c2 : |μ * A - a * s * l * B| ≤ T * (G / M / 16 - 1 / 2) := by
    rw [show μ * A - a * s * l * B = μ * (A - s * B) + (μ - a * l) * (s * B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul μ, abs_mul (μ - a * l), abs_mul s, abs_of_nonneg m0, abs_of_pos hs]
    have u1 : μ * |A - s * B| ≤ (a * (9 / 8)) * (2 ^ 17 * (2 * Λ ^ 2)) :=
      mul_le_mul (m1.trans (by gcongr)) (hA.trans (by gcongr)) (abs_nonneg _) (by positivity)
    have u2 : |μ - a * l| * (s * |B|) ≤ 1 * (s * (2 ^ 17 * Λ)) :=
      mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (by gcongr) (by positivity) one_pos.le
    rw [show T * (G / M / 16 - 1 / 2) = G * T / (16 * M) - T / 2 by ring, e, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add u1 u2) (T / 2)) (by positivity)).trans ?_
    have v1 := mul_le_mul_of_nonneg_left h6 ha.le
    have v2 := mul_le_mul_of_nonneg_left h7 hs.le
    have v3 := mul_le_mul_of_nonneg_left h4 hT.le
    have v4 := mul_pos ha hs
    nlinarith
  have c3 : |μ * A / T - G * (l / 2 ^ 21 * B)| ≤ G / M / 16 - 1 / 2 := by
    have e1 : a * s * l * B = G * T * (l / 2 ^ 21 * B) := by rw [e]; ring
    rw [show μ * A / T - G * (l / 2 ^ 21 * B) = (μ * A - G * T * (l / 2 ^ 21 * B)) / T by field_simp, ← e1, abs_div, abs_of_pos hT, div_le_iff₀ hT, mul_comm _ T]
    exact c2
  refine ⟨c1, c3, ?_⟩
  have h2 := abs_add_le (μ * A / T - G * (l / 2 ^ 21 * B)) (G * (l / 2 ^ 21 * B))
  rw [sub_add_cancel, abs_mul G, abs_of_pos hG] at h2
  have h3 := mul_le_mul_of_nonneg_left c1 hG.le
  have h5 : G ≤ N * 16 := by nlinarith
  have h8 : G / M ≤ N * 16 / 2 ^ 20 := div_le_div₀ (by linarith) h5 (by norm_num) hM
  nlinarith

/- ### The row -/

/-- **Piece 2.** One part of `G` on all turns. -/
theorem rowG_spec {Q : Par} {k : CP} (h : GoodF Q k) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK w) {f : ℤ × ℤ → ℤ} (hf : ((coefs f w).map Int.natAbs).sum ≤ 2 ^ 17) :
    ∃ g : ℕ → ℤ, IsPack Q.F Q.n (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu k w)) (fun j => g j + 2 ^ (Q.sm + 2)) ∧
      ∀ j < Q.n, 2 * |g j| ≤ 3 * 2 ^ Q.sm ∧ |(g j : ℝ) - 2 ^ k.sg * gpart f w (nodeB Q r j)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 ∧ |gpart f w (nodeB Q r j)| ≤ 9 / 8 * 2 ^ Q.L / 16 := by
  obtain ⟨h7, d, hd⟩ := base_spec h hr
  have hn : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six
  have n0 : 0 < Q.n := Nat.mul_pos (by have := h.good.c_lo; omega) h.good.nc_pos
  have H0 : 0 < Q.n / 6 := by omega
  have t1 := h.t_lo
  have h2 := h.h2
  have F0 : 0 < Q.F := by omega
  have hc := r_comb (coefs f w) (baseQ Q k r) (biases k) d h7 rfl fun m hm => ⟨(hd m hm).1, (hd m hm).2.1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, A = fun i => ∑ m ∈ Finset.range (coefs f w).length, (coefs f w).getD m 0 * d m i := ⟨_, rfl⟩
  obtain ⟨l0, l1, m1, m2⟩ := r_mu k w
  have pw : ∀ {x y : ℕ}, x ≤ y → (2 : ℝ) ^ x ≤ 2 ^ y := fun hxy => pow_le_pow_right₀ (by norm_num) hxy
  have key : ∀ i < Q.n / 6, |gpart f w (nodeB Q r i)| ≤ 9 / 8 * 2 ^ Q.L / 16 ∧
      |(mu k w : ℝ) * A i / 2 ^ k.t - 2 ^ k.sg * gpart f w (nodeB Q r i)| ≤ 2 ^ k.sg / 2 ^ k.sm / 16 - 1 / 2 ∧ |(mu k w : ℝ) * A i / 2 ^ k.t| ≤ 3 / 2 * 2 ^ Q.sm - 1 / 2 := by
    intro i hi
    have e4 : (4 : ℝ) ^ Q.L = (2 ^ Q.L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine r_real (a := 2 ^ k.a) (s := 2 ^ k.s) (S := (((coefs f w).map Int.natAbs).sum : ℕ)) (by positivity) (by positivity) (by positivity) (by positivity) (pw h.sm_lo)
      (one_le_pow₀ (by norm_num)) ?_ ?_ ?_ ?_ ?_ (by exact_mod_cast hf) ?_ (r_sum (coefs f w) _ fun m _ => r_bv r i m) l0 l1 (Nat.cast_nonneg _) m1 m2
    · rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := h.t_hi
      unfold CP.sg
      omega
    · have := pw h.h1
      rw [pow_add, pow_add] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h4
      rw [pow_add] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h6
      rw [pow_add, pow_add, mul_comm 2 Q.L, pow_mul] at this
      norm_num at this ⊢
      exact this
    · have := pw h.h7
      rw [pow_add, pow_add] at this
      norm_num at this ⊢
      exact this
    · have h3 := r_sum (coefs f w) (fun m => (d m i : ℝ) - 2 ^ k.s * bv (nodeB Q r i) m) (E := 2 * (2 ^ Q.L) ^ 2) fun m hm => by
        refine ((hd m hm).2.2 i hi).2.trans ?_
        have : (1 : ℝ) ≤ (2 ^ Q.L) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
        split_ifs
        · rw [e4]
        · linarith
      refine le_trans (le_of_eq (congrArg abs ?_)) h3
      rw [hA]
      push_cast
      rw [Finset.mul_sum]
      change _ - ∑ m ∈ Finset.range (coefs f w).length, _ = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
  have eT : (2 : ℤ) ^ k.t = 2 * 2 ^ (k.t - 1) := by rw [← pow_succ']; congr 1; omega
  have e8 : (2 : ℤ) ^ (k.t + (Q.sm + 3)) = 8 * (2 ^ Q.sm * 2 ^ k.t) := by rw [pow_add, pow_add]; ring
  have hZ : ∀ i < Q.n / 6, 0 ≤ (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t ∧
      (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t < 2 ^ (k.t + (Q.sm + 3)) := by
    intro i hi
    have h3 := (key i hi).2.2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k.t), div_le_iff₀ (by positivity)] at h3
    have h4 : 2 * |(mu k w : ℝ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by linarith
    have h5 : 2 * |(mu k w : ℤ) * A i| ≤ (3 * 2 ^ Q.sm - 1) * 2 ^ k.t := by exact_mod_cast h4
    have h6 := neg_abs_le ((mu k w : ℤ) * A i)
    have h7 := le_abs_self ((mu k w : ℤ) * A i)
    have h8 : (0 : ℤ) < 2 ^ Q.sm * 2 ^ k.t := by positivity
    have h9 : (0 : ℤ) < 2 ^ (k.t - 1) := by positivity
    rw [e8, pow_add _ Q.sm 2]
    constructor <;> nlinarith
  have p1 := (((hc.smul (mu k w)).add (const_pack F0 _ (2 ^ (Q.sm + 2 + k.t) + 2 ^ (k.t - 1)))).sub (const_pack F0 _ (mu k w * biasS (coefs f w) (biases k))) fun i hi => by
    have h3 := (hZ i hi).1
    rw [hA] at h3
    push_cast
    rw [pow_add _ (Q.sm + 2) k.t]
    linarith).congr (g := fun i => (mu k w : ℤ) * A i + 2 ^ (k.t - 1) + 2 ^ (Q.sm + 2) * 2 ^ k.t) fun i _ => by
      rw [hA]
      push_cast
      rw [pow_add _ (Q.sm + 2) k.t]
      ring
  have p2 := p1.mask (s := k.t) (m := Q.sm + 3) F0 (fun i hi => (hZ i hi).1) (fun i hi => (hZ i hi).2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))) (by omega)
    fun i hi => (hZ i hi).2
  have p3 : IsPack Q.F (Q.n / 6 * 6) (rowG Q k (Q.n / 6) (baseQ Q k r) (coefs f w) (mu k w)) _ := (rep_pack (Nat.mul_pos H0 F0) 6).nest p2
  rw [hn] at p3
  refine ⟨fun j => ((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t, p3.congr fun j _ => ?_, fun j _ => ?_⟩
  · beta_reduce
    rw [one_mul, Int.add_mul_ediv_right _ _ (by positivity)]
  · beta_reduce
    have eg : gpart f w (nodeB Q r j) = gpart f w (nodeB Q r (j % (Q.n / 6))) := by
      have : nodeB Q r j = nodeB Q r (j % (Q.n / 6)) + π / 3 * ((j / (Q.n / 6) : ℕ) : ℝ) := by
        have e1 : (Q.nn : ℝ) = Q.mm * (((Q.n / 6 : ℕ) : ℝ) * 6) := by
          have := h.good.nn_eq
          rw [← hn] at this
          exact_mod_cast this
        have e2 : (j : ℝ) = ((Q.n / 6 : ℕ) : ℝ) * ((j / (Q.n / 6) : ℕ) : ℝ) + ((j % (Q.n / 6) : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod j (Q.n / 6)).symm
        have e3 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
        unfold nodeB
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        nth_rw 1 [e2]
        rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff e3.ne', e1]
        ring
      unfold gpart
      rw [this, r_per]
    rw [eg]
    obtain ⟨k1, k2, k3⟩ := key (j % (Q.n / 6)) (Nat.mod_lt _ H0)
    have fe := Tab.floor_err ((mu k w : ℤ) * A (j % (Q.n / 6))) t1
    rw [Int.cast_mul, Int.cast_natCast] at fe
    refine ⟨?_, ?_, k1⟩
    · have h3 := abs_sub_abs_le_abs_sub ((((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ) ((mu k w : ℝ) * A (j % (Q.n / 6)) / 2 ^ k.t)
      have h4 : 2 * |((((mu k w : ℤ) * A (j % (Q.n / 6)) + 2 ^ (k.t - 1)) / 2 ^ k.t : ℤ) : ℝ)| ≤ 3 * 2 ^ Q.sm := by linarith
      exact_mod_cast h4
    · linarith [(abs_sub_le _ _ _).trans (add_le_add fe k2)]

end E99Hoop.Slim.S02
