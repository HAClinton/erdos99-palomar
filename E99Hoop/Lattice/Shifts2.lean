module

public import E99Hoop.Lattice.Shifts

@[expose] public section

/-!
# One lattice on a clean disk: near constant functions, and carrying values along lines (Lean push HD2, task D)

- `rho`: the rotation of the grid by 120°, which turns `E 0` to `E 1` to `E 2` and keeps the hexagons.
- `nearConst : NearConst`: a function that hardly changes under short shifts along two of the three directions is nearly constant on a
  slightly smaller hexagon.
- `carry : Carry`. Let `W i` hardly change along direction `i` in the hexagon of size `1.15 r`, and let the sum of `|W i - 1|` over the
  hexagon of size `0.9 r` be at most `K'`. The set `A i` holds the nodes `n` of the large hexagon with `|ell i n| ≤ 0.575 r`, where
  `ell i` is the linear form that is constant along `E i`. The line through such a node along `E i` meets the hexagon of size `0.9 r`,
  so finitely many shifts carry the bound to `A i` (`transport`). The three numbers `ell i n` add up to 0 and differ by at most `1.15 r`,
  so two of them are at most `0.575 r` in modulus: every node is in two of the sets.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/- ### The rotation -/

/-- The rotation by 120°. -/
def rho (n : G) : G := (-n.2, n.1 - n.2)

theorem rho_add (n h : G) : rho (n + h) = rho n + rho h := by
  ext <;> simp [rho] <;> ring

theorem rho_smul_E (t : ℤ) (j : Fin 3) : rho (t • E j) = t • E (j + 1) := by
  fin_cases j <;> ext <;> simp [rho, E]

theorem rho_rho_rho (n : G) : rho (rho (rho n)) = n := by
  ext <;> simp [rho]
  ring

theorem rho_injective : Function.Injective rho := fun x y h => by
  rw [← rho_rho_rho x, ← rho_rho_rho y, h]

theorem hN_rho (n : G) : hN (rho n) = hN n := by
  simp only [hN, rho]
  rw [show 2 * -n.2 - (n.1 - n.2) = -(n.1 + n.2) by ring, show 2 * (n.1 - n.2) - -n.2 = 2 * n.1 - n.2 by ring,
    show -n.2 + (n.1 - n.2) = -(2 * n.2 - n.1) by ring, abs_neg, abs_neg]
  rw [max_comm, max_assoc]

theorem rho_mem_HX {r : ℝ} {n : G} : rho n ∈ HX r ↔ n ∈ HX r := by
  rw [mem_HX, mem_HX, hN_rho]

theorem ell_rho (i : Fin 3) (n : G) : ell (i + 1) (rho n) = ell i n := by
  fin_cases i <;> simp [ell, rho]
  ring

theorem image_rho_HX (r : ℝ) : (HX r).image rho = HX r := by
  ext n
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact rho_mem_HX.2 hm
  · intro hn
    exact ⟨rho (rho n), rho_mem_HX.2 (rho_mem_HX.2 hn), rho_rho_rho n⟩

theorem sum_rho_HX (f : G → ℝ) (r : ℝ) : ∑ n ∈ HX r, f (rho n) = ∑ n ∈ HX r, f n := by
  conv_rhs => rw [← image_rho_HX r]
  rw [Finset.sum_image (fun _ _ _ _ h => rho_injective h)]

theorem Dh_rho (a : G → ℂ) (r : ℝ) (h : G) : Dh (fun n => a (rho n)) r h = Dh a r (rho h) := by
  rw [Dh, Dh, Finset.sum_filter, Finset.sum_filter,
    ← sum_rho_HX (fun n => if n + rho h ∈ HX r then ‖a (n + rho h) - a n‖ else 0) r]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [← rho_add, rho_mem_HX]

theorem shiftLE_rho {a : G → ℂ} {r : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r (j + 1) t K) :
    ShiftLE (fun n => a (rho n)) r j t K := by
  rw [shiftLE_iff] at *
  rw [Dh_rho, rho_smul_E]
  exact h

/- ### Near constant -/

/-- The case of the directions 0 and 1: move along `E 0` to `a ≈ b/2`, along `E 1` to `b ≈ 0`, along `E 0` to `a ≈ 0`; then the box. -/
theorem nearConst01 (τ : ℝ) (hτ : 0 < τ) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ), 0 ≤ K →
    (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r 0 t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r 1 t K) →
    ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c ≤ τ ∧ c ≤ 1 / 200 :=
    ⟨min (τ / 2) (1 / 200), by positivity, by linarith [min_le_left (τ / 2) (1 / 200)], min_le_right _ _⟩
  set M : ℕ := ⌈4 / c⌉₊ with hM
  have hM1 : 4 / c ≤ M := Nat.le_ceil _
  set N : ℝ := 2 * M + 1 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨N * (M + N * (M + N * (M + 4))), max 200 (2 / c), by positivity, ?_⟩
  intro r hr a K hK h0 h1
  have hr1 : 200 ≤ r := (le_max_left _ _).trans hr
  have hr2 : 2 / c ≤ r := (le_max_right _ _).trans hr
  have hr3 : 2 ≤ c * r := by rwa [div_le_iff₀ hc0, mul_comm] at hr2
  set q : ℤ := ⌊c * r⌋ with hq
  have q1 : (q : ℝ) ≤ c * r := Int.floor_le _
  have q2 : c * r < q + 1 := Int.lt_floor_add_one _
  have q3 : (0 : ℝ) < q := by linarith
  have q4 : 0 < q := by exact_mod_cast q3
  have q5 : (q : ℝ) ≤ r / 200 := by nlinarith
  have q6 : 2 * (q : ℝ) ≤ τ * r := by nlinarith
  have q7 : 2 * r ≤ M * q := by
    have e1 : 2 * r = 4 / c * (c * r / 2) := by field_simp; ring
    rw [e1]
    exact mul_le_mul hM1 (by linarith) (by positivity) (by positivity)
  -- the shifts
  have hs : ∀ j : Fin 3, (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → ∀ s ∈ Finset.Icc (-(M : ℤ)) M, Dh a r ((s * q) • E j) ≤ M * K := by
    intro j hj s hs
    exact Dh_int_mul hK q4.le (Dh_int hj (by rw [abs_of_pos q3]; linarith)) hs
  have hl : ∀ j : Fin 3, (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E j) ≤ K := by
    intro j hj s hs
    refine Dh_int hj (le_trans ?_ q6)
    rw [Finset.mem_Icc, ← abs_le] at hs
    exact_mod_cast hs
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = N := by
    rw [Int.card_Icc, hN]
    have : (((M : ℤ) + 1 - -(M : ℤ)).toNat : ℤ) = 2 * M + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have hBx : Bx q ⊆ HX r := by
    intro n hn
    obtain ⟨b1, b2⟩ := mem_Bx.1 hn
    rw [abs_le] at b1 b2
    rw [mem_HX_iff, abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2]
  obtain ⟨A, hA⟩ := box hK q4.le hBx (hl 0 h0) (hl 1 h1)
  set S1 := (HX r).filter (fun n => |(n.1 : ℝ)| ≤ 35 / 100 * r) with hS1
  set S2 := (HX r).filter (fun n => |(n.1 : ℝ)| ≤ 35 / 100 * r ∧ |(n.2 : ℝ)| ≤ q) with hS2
  -- third move
  have t3 : ∑ n ∈ S2, ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ Bx q, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 0) A (Finset.filter_subset _ _) hBx (hs 0 h0) ?_
    intro n hn
    obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hn
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := 0) (M := M) q4 (by
      push_cast; rw [zero_sub, abs_neg]; linarith)
    refine ⟨s, hs1, mem_Bx.2 ⟨?_, ?_⟩⟩
    · simpa using hs2
    · simpa using a2
  -- second move
  have t2 : ∑ n ∈ S1, ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ S2, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 1) A (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hs 1 h1) ?_
    intro n hn
    obtain ⟨a0, a1⟩ := Finset.mem_filter.1 hn
    have a2 := (HX_coord a0).2
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.2) (y := 0) (M := M) q4 (by
      push_cast; rw [zero_sub, abs_neg]; linarith)
    have e1 : ((n + (s * q) • E 1).1 : ℝ) = n.1 := by simp
    have e2 : |((n + (s * q) • E 1).2 : ℝ)| ≤ q := by simpa using hs2
    refine ⟨s, hs1, Finset.mem_filter.2 ⟨?_, by rw [e1]; exact a1, e2⟩⟩
    rw [mem_HX_iff, e1]
    rw [abs_le] at a1 e2
    rw [abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a1.1, a1.2, e2.1, e2.2]
  -- first move
  have t1 : ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ S1, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 0) A (HX_mono (by linarith)) (Finset.filter_subset _ _) (hs 0 h0) ?_
    intro n hn
    obtain ⟨a1, a2⟩ := HX_coord hn
    rw [abs_le] at a1 a2
    have y1 : (2 : ℝ) * ((n.2 / 2 : ℤ) : ℝ) ≤ n.2 := by
      have : 2 * (n.2 / 2) ≤ n.2 := by omega
      exact_mod_cast this
    have y2 : (n.2 : ℝ) ≤ 2 * ((n.2 / 2 : ℤ) : ℝ) + 1 := by
      have : n.2 ≤ 2 * (n.2 / 2) + 1 := by omega
      exact_mod_cast this
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := n.2 / 2) (M := M) q4 (by
      push_cast
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
    have e1 : ((n + (s * q) • E 0).2 : ℝ) = n.2 := by simp
    have e2 : ((n + (s * q) • E 0).1 : ℝ) = ((n.1 + s * q : ℤ) : ℝ) := by simp
    set z : ℝ := ((n.1 + s * q : ℤ) : ℝ)
    rw [abs_le] at hs2
    refine ⟨s, hs1, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
    · rw [mem_HX_iff, e1, e2, abs_le, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs2.1, hs2.2, a2.1, a2.2]
    · rw [e2, abs_le]
      constructor <;> linarith [hs2.1, hs2.2, a2.1, a2.2]
  refine ⟨A, ?_⟩
  have u3 : ∑ n ∈ S2, ‖a n - A‖ ≤ N * (M * K + 4 * K) := t3.trans (by gcongr)
  have u2 : ∑ n ∈ S1, ‖a n - A‖ ≤ N * (M * K + N * (M * K + 4 * K)) := t2.trans (by gcongr)
  have u1 : ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ N * (M * K + N * (M * K + N * (M * K + 4 * K))) := t1.trans (by gcongr)
  refine u1.trans (le_of_eq ?_)
  ring

/-- **Near constant.** -/
theorem nearConst : NearConst := by
  intro τ hτ
  obtain ⟨C, r₁, hC, h⟩ := nearConst01 τ hτ
  refine ⟨C, r₁, hC, fun r hr => ?_⟩
  -- the pair `(j, j+1)`
  have step : ∀ j : Fin 3, (∀ (a : G → ℂ) (K : ℝ), 0 ≤ K → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) →
      (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1) t K) → ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K) →
      ∀ (a : G → ℂ) (K : ℝ), 0 ≤ K → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1) t K) →
      (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1 + 1) t K) → ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
    intro j hj a K hK h1 h2
    obtain ⟨A, hA⟩ := hj (fun n => a (rho n)) K hK (fun t ht => shiftLE_rho (h1 t ht)) (fun t ht => shiftLE_rho (h2 t ht))
    exact ⟨A, by rwa [sum_rho_HX (fun n => ‖a n - A‖)] at hA⟩
  have p0 := h r hr
  have p1 := step 0 p0
  have p2 := step 1 p1
  intro a K j k hK hjk hj hk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact p0 a K hK hj hk
  · exact p2 a K hK hk hj
  · exact p0 a K hK hk hj
  · exact absurd rfl hjk
  · exact p1 a K hK hj hk
  · exact p2 a K hK hj hk
  · exact p1 a K hK hk hj
  · exact absurd rfl hjk

/- ### Carrying values along lines -/

/-- The set `A i`. -/
def Aset (r : ℝ) (i : Fin 3) : Finset G := (HX (115 / 100 * r)).filter fun n => |(ell i n : ℝ)| ≤ 575 / 1000 * r

/-- From `A i` a multiple of `q` steps along `E i` leads to the hexagon of size `0.9 r`. -/
def Reach (r : ℝ) (q : ℤ) (i : Fin 3) : Prop :=
  ∀ n ∈ Aset r i, ∃ s ∈ Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ), n + (s * q) • E i ∈ HX (9 / 10 * r)

theorem reach_zero {r : ℝ} {q : ℤ} (hr : 200 ≤ r) (q1 : (q : ℝ) ≤ r / 100) (q2 : r / 200 ≤ q) : Reach r q 0 := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  have h2' : |(n.2 : ℝ)| ≤ 575 / 1000 * r := by simpa [ell] using h2
  have a1 := (HX_coord h1).1
  rw [abs_le] at a1 h2'
  have q3 : (0 : ℝ) < q := by linarith
  have q4 : 0 < q := by exact_mod_cast q3
  have y1 : (2 : ℝ) * ((n.2 / 2 : ℤ) : ℝ) ≤ n.2 := by
    have : 2 * (n.2 / 2) ≤ n.2 := by omega
    exact_mod_cast this
  have y2 : (n.2 : ℝ) ≤ 2 * ((n.2 / 2 : ℤ) : ℝ) + 1 := by
    have : n.2 ≤ 2 * (n.2 / 2) + 1 := by omega
    exact_mod_cast this
  obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := n.2 / 2) (M := 400) q4 (by
    push_cast
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, h2'.1, h2'.2])
  have e1 : ((n + (s * q) • E 0).2 : ℝ) = n.2 := by simp
  have e2 : ((n + (s * q) • E 0).1 : ℝ) = ((n.1 + s * q : ℤ) : ℝ) := by simp
  refine ⟨s, hs1, ?_⟩
  set z : ℝ := ((n.1 + s * q : ℤ) : ℝ)
  rw [abs_le] at hs2
  rw [mem_HX_iff, e1, e2, abs_le, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs2.1, hs2.2, h2'.1, h2'.2]

theorem reach_succ {r : ℝ} {q : ℤ} {i : Fin 3} (h : Reach r q i) : Reach r q (i + 1) := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  obtain ⟨m, rfl⟩ : ∃ m, rho m = n := ⟨rho (rho n), rho_rho_rho n⟩
  rw [rho_mem_HX] at h1
  rw [ell_rho] at h2
  obtain ⟨s, hs, hs'⟩ := h m (Finset.mem_filter.2 ⟨h1, h2⟩)
  refine ⟨s, hs, ?_⟩
  rw [← rho_smul_E, ← rho_add, rho_mem_HX]
  exact hs'

theorem reach {r : ℝ} {q : ℤ} (hr : 200 ≤ r) (q1 : (q : ℝ) ≤ r / 100) (q2 : r / 200 ≤ q) (i : Fin 3) : Reach r q i := by
  have h0 := reach_zero hr q1 q2
  have h1 := reach_succ h0
  have h2 := reach_succ h1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Two of the three forms are small at every node of the hexagon. -/
theorem two_small {r : ℝ} {n : G} (hn : n ∈ HX (115 / 100 * r)) : ∃ i j, i ≠ j ∧ n ∈ Aset r i ∧ n ∈ Aset r j := by
  have hA : ∀ i, |(ell i n : ℝ)| ≤ 575 / 1000 * r → n ∈ Aset r i := fun i h => Finset.mem_filter.2 ⟨hn, h⟩
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  have e0 : (ell 0 n : ℝ) = n.2 := by simp [ell]
  have e1 : (ell 1 n : ℝ) = -n.1 := by simp [ell]
  have e2 : (ell 2 n : ℝ) = n.1 - n.2 := by simp [ell]
  rw [abs_le] at h1 h2 h3
  -- if two are large, their sum or difference is too large
  by_cases c0 : |(ell 0 n : ℝ)| ≤ 575 / 1000 * r
  · by_cases c1 : |(ell 1 n : ℝ)| ≤ 575 / 1000 * r
    · exact ⟨0, 1, by decide, hA 0 c0, hA 1 c1⟩
    · refine ⟨0, 2, by decide, hA 0 c0, hA 2 ?_⟩
      rw [e1, not_le, lt_abs] at c1
      rw [e2, abs_le]
      rw [e0, abs_le] at c0
      rcases c1 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, c0.1, c0.2]
  · rw [e0, not_le, lt_abs] at c0
    refine ⟨1, 2, by decide, hA 1 ?_, hA 2 ?_⟩
    · rw [e1, abs_le]
      rcases c0 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · rw [e2, abs_le]
      rcases c0 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Carrying values along lines.** -/
theorem carry : Carry := by
  refine ⟨801, 200, by norm_num, ?_⟩
  intro r hr W K K' hK hK' hW hW'
  set q : ℤ := ⌊r / 100⌋ with hq
  have q1 : (q : ℝ) ≤ r / 100 := Int.floor_le _
  have q2 : r / 100 < q + 1 := Int.lt_floor_add_one _
  have q3 : r / 200 ≤ q := by linarith
  refine ⟨Aset r, fun n hn => two_small hn, fun i => ⟨Finset.filter_subset _ _, ?_⟩⟩
  have hr' : (200 : ℝ) ≤ r := hr
  have h1 := transport (a := W i) (r := 115 / 100 * r) (B := K) (S := Aset r i) (S' := HX (9 / 10 * r))
    (Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)) (fun s => (s * q) • E i) 1 (Finset.filter_subset _ _) (HX_mono (by linarith))
    (fun s _ => Dh_int (L := |((s * q : ℤ) : ℝ)|) (fun t _ => hW i t) le_rfl) (reach hr' q1 q3 i)
  have hcard : ((Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)).card : ℝ) = 801 := by
    have h : (Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)).card = 801 := by
      rw [Int.card_Icc]
      rfl
    rw [h]
    norm_num
  rw [hcard] at h1
  refine h1.trans ?_
  have := hW' i
  gcongr

end

end E99Hoop.Lat
