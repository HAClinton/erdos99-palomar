module

public import E99Hoop.Basic

@[expose] public section

/-!
# One lattice on a clean disk, 1: the triangular grid of nodes, and the abstract data of the wave argument (Lean push HD2)

The proof of `LDTWO:D2` (referee sk295's repairs) is done with finite sums over a triangular grid of nodes instead of integrals over the disk.
Nodes are pairs of whole numbers `n = (a, b)`, standing for the point `x + a d₀ + b d₁`, where `d₀ + d₁ + d₂ = 0` are the three directions
of the shortest dual vectors. `E j` is the step along `d_j`; `hN` is a hexagonal norm, `HX r` the hexagon `hN ≤ r`.

`ph δ k` = `2π⟨a_i(θ+δ) - a_i(θ), d_j⟩` for `k = i - j`: the phase of the `i`-th wave of a lattice turned by `δ` along one step `d_j`.
`WaveData D δ u μ`: on the nodes of `HX D` the unit waves `u i` with local tilts `δ` obey the local law up to the errors `μ`.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- The nodes. -/
abbrev G := ℤ × ℤ

/-- The three steps, with sum zero. -/
def E : Fin 3 → G := ![(1, 0), (0, 1), (-1, -1)]

@[simp] theorem E_zero : E 0 = (1, 0) := rfl
@[simp] theorem E_one : E 1 = (0, 1) := rfl
@[simp] theorem E_two : E 2 = (-1, -1) := rfl

theorem E_sum : E 0 + E 1 + E 2 = 0 := by decide

/-- The hexagonal norm: `hN n / 2` is the largest of the three `|⟨z, d_j⟩|`. -/
def hN (n : G) : ℤ := max |2 * n.1 - n.2| (max |2 * n.2 - n.1| |n.1 + n.2|)

theorem hN_le {n : G} {r : ℤ} : hN n ≤ r ↔ |2 * n.1 - n.2| ≤ r ∧ |2 * n.2 - n.1| ≤ r ∧ |n.1 + n.2| ≤ r := by
  rw [hN, max_le_iff, max_le_iff]

theorem hN_nonneg (n : G) : 0 ≤ hN n := (abs_nonneg _).trans (le_max_left _ _)

theorem hN_add (n h : G) : hN (n + h) ≤ hN n + hN h := by
  obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
  obtain ⟨b1, b2, b3⟩ := hN_le.1 (le_refl (hN h))
  rw [hN_le]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [abs_le] at *
  rw [abs_le] at *
  rw [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

theorem hN_neg (n : G) : hN (-n) = hN n := by
  simp only [hN, Prod.fst_neg, Prod.snd_neg]
  rw [show 2 * -n.1 - -n.2 = -(2 * n.1 - n.2) by ring, show 2 * -n.2 - -n.1 = -(2 * n.2 - n.1) by ring,
    show -n.1 + -n.2 = -(n.1 + n.2) by ring, abs_neg, abs_neg, abs_neg]

theorem hN_zsmul_E (t : ℤ) (j : Fin 3) : hN (t • E j) = 2 * |t| := by
  have h2 : |2 * t| = 2 * |t| := by rw [abs_mul, abs_two]
  have h0 := abs_nonneg t
  fin_cases j <;> simp [hN, h2, abs_neg]
  · linarith
  · linarith
  · rw [show -(2 * t) + t = -t by ring, show -t + -t = -(2 * t) by ring, abs_neg, abs_neg, h2]
    simp
    linarith

theorem hN_smul_E (t : ℕ) (j : Fin 3) : hN (t • E j) = 2 * t := by
  rw [← natCast_zsmul, hN_zsmul_E, Nat.abs_cast]

/-- The hexagon of the nodes with `hN n ≤ r`. -/
def HX (r : ℝ) : Finset G := ((Finset.Icc (-⌊r⌋) ⌊r⌋) ×ˢ (Finset.Icc (-⌊r⌋) ⌊r⌋)).filter fun n => (hN n : ℝ) ≤ r

theorem mem_HX {r : ℝ} {n : G} : n ∈ HX r ↔ (hN n : ℝ) ≤ r := by
  rw [HX, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : hN n ≤ ⌊r⌋ := Int.le_floor.2 h
  obtain ⟨a1, a2, a3⟩ := hN_le.1 h1
  rw [abs_le] at a1 a2 a3
  have h0 := (hN_nonneg n).trans h1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem HX_mono {r s : ℝ} (h : r ≤ s) : HX r ⊆ HX s := fun _ hn => mem_HX.2 ((mem_HX.1 hn).trans h)

theorem add_mem_HX {r s : ℝ} {n h : G} (hn : n ∈ HX r) (hh : (hN h : ℝ) ≤ s) : n + h ∈ HX (r + s) := by
  rw [mem_HX] at *
  have : (hN (n + h) : ℝ) ≤ hN n + hN h := by exact_mod_cast hN_add n h
  linarith

theorem add_smul_E_mem {r : ℝ} {n : G} (hn : n ∈ HX r) (t : ℕ) (j : Fin 3) : n + t • E j ∈ HX (r + 2 * t) :=
  add_mem_HX hn (by rw [hN_smul_E]; push_cast; exact le_rfl)

/-- `|a|, |b| ≤ 2r/3` in the hexagon. -/
theorem HX_coord {r : ℝ} {n : G} (hn : n ∈ HX r) : |(n.1 : ℝ)| ≤ 2 * r / 3 ∧ |(n.2 : ℝ)| ≤ 2 * r / 3 := by
  rw [mem_HX] at hn
  obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
  have a1' : |2 * (n.1 : ℝ) - n.2| ≤ r := le_trans (by exact_mod_cast a1) hn
  have a2' : |2 * (n.2 : ℝ) - n.1| ≤ r := le_trans (by exact_mod_cast a2) hn
  have a3' : |(n.1 : ℝ) + n.2| ≤ r := le_trans (by exact_mod_cast a3) hn
  simp only [abs_le] at *
  exact ⟨⟨by linarith [a1'.1, a3'.1], by linarith [a1'.2, a3'.2]⟩, by linarith [a2'.1, a3'.1], by linarith [a2'.2, a3'.2]⟩

theorem mem_HX_iff {r : ℝ} {n : G} :
    n ∈ HX r ↔ |2 * (n.1 : ℝ) - n.2| ≤ r ∧ |2 * (n.2 : ℝ) - n.1| ≤ r ∧ |(n.1 : ℝ) + n.2| ≤ r := by
  rw [mem_HX]
  constructor
  · intro hn
    obtain ⟨a1, a2, a3⟩ := hN_le.1 (le_refl (hN n))
    exact ⟨le_trans (by exact_mod_cast a1) hn, le_trans (by exact_mod_cast a2) hn, le_trans (by exact_mod_cast a3) hn⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hN]
    push_cast
    exact max_le h1 (max_le h2 h3)

/-- The nodes between two nodes on a line along `E j` stay in the hexagon. -/
theorem HX_between {r : ℝ} {n : G} {j : Fin 3} {s t : ℤ} (hn : n ∈ HX r) (ht : n + t • E j ∈ HX r) (h0 : 0 ≤ s) (h1 : s ≤ t) :
    n + s • E j ∈ HX r := by
  rw [mem_HX_iff] at *
  have h0' : (0 : ℝ) ≤ s := by exact_mod_cast h0
  have h1' : (s : ℝ) ≤ t := by exact_mod_cast h1
  obtain ⟨a1, a2, a3⟩ := hn
  obtain ⟨b1, b2, b3⟩ := ht
  fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, E_zero, E_one, E_two, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one, mul_zero, mul_neg,
      Int.cast_add, Int.cast_neg, Int.cast_zero, abs_le] at * <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

theorem card_HX_le {r : ℝ} (hr : 1 ≤ r) : ((HX r).card : ℝ) ≤ 6 * r ^ 2 := by
  set k : ℤ := ⌊2 * r / 3⌋ with hk
  have hsub : HX r ⊆ Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k := by
    intro n hn
    obtain ⟨h1, h2⟩ := HX_coord hn
    have h1' : |n.1| ≤ k := Int.le_floor.2 (by exact_mod_cast h1)
    have h2' : |n.2| ≤ k := Int.le_floor.2 (by exact_mod_cast h2)
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.1 h1', abs_le.1 h2'⟩
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : ((k + 1 - -k).toNat : ℝ) = 2 * k + 1 := by
    have : ((k + 1 - -k).toNat : ℤ) = 2 * k + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h3 : ((HX r).card : ℝ) ≤ (2 * k + 1) * (2 * k + 1) := by
    rw [← h2]
    exact_mod_cast h1
  have h4 : (k : ℝ) ≤ 2 * r / 3 := Int.floor_le _
  have h5 : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  nlinarith

theorem le_card_HX {r : ℝ} (hr : 0 ≤ r) : r ^ 2 / 4 ≤ ((HX r).card : ℝ) := by
  set k : ℤ := ⌊r / 2⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have hk1 : (k : ℝ) ≤ r / 2 := Int.floor_le _
  have hk2 : r / 2 < k + 1 := Int.lt_floor_add_one _
  have hsub : Finset.Icc 0 k ×ˢ Finset.Icc 0 k ⊆ HX r := by
    intro n hn
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hn
    have a1' : (0 : ℝ) ≤ n.1 := by exact_mod_cast a1
    have a2' : (n.1 : ℝ) ≤ k := by exact_mod_cast a2
    have b1' : (0 : ℝ) ≤ n.2 := by exact_mod_cast b1
    have b2' : (n.2 : ℝ) ≤ k := by exact_mod_cast b2
    rw [mem_HX_iff, abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc] at h1
  have h2 : ((k + 1 - 0).toNat : ℝ) = k + 1 := by
    have : ((k + 1 - 0).toNat : ℤ) = k + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have h3 : ((k : ℝ) + 1) * (k + 1) ≤ ((HX r).card : ℝ) := by
    rw [← h2]
    exact_mod_cast h1
  nlinarith

/-- Shifting a sum of nonnegative terms. -/
theorem sum_shift_le {r s : ℝ} (f : G → ℝ) (hf : ∀ n, 0 ≤ f n) (h : G) (hs : r + hN h ≤ s) : ∑ n ∈ HX r, f (n + h) ≤ ∑ n ∈ HX s, f n := by
  rw [← Finset.sum_image (s := HX r) (g := fun n => n + h) (f := f) (fun _ _ _ _ hab => add_right_cancel hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
  exact HX_mono hs (add_mem_HX hm le_rfl)

/- ### Phases and the cut-off -/

/-- `2π⟨a_i(θ+δ) - a_i(θ), d_j⟩`, `k = i - j`, the dual vectors having length `2/√3`. -/
def ph (δ : ℝ) (k : Fin 3) : ℝ := 2 * π * (2 / √3) * (Real.cos (δ + 2 * π * (k.val : ℝ) / 3) - Real.cos (2 * π * (k.val : ℝ) / 3))

/-- The factor of the `i`-th wave along the step `d_j`, `k = i - j`. -/
def zt (δ : ℝ) (k : Fin 3) : ℂ := Complex.exp (Complex.I * (ph δ k : ℝ))

theorem norm_zt (δ : ℝ) (k : Fin 3) : ‖zt δ k‖ = 1 := by
  rw [zt, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The smooth cut-off: 1 for `|δ| ≤ 1/6`, 0 for `|δ| ≥ 1/3` (radians). -/
def chiBump : ContDiffBump (0 : ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

def chi (δ : ℝ) : ℝ := chiBump δ

theorem chi_nonneg (δ : ℝ) : 0 ≤ chi δ := chiBump.nonneg
theorem chi_le_one (δ : ℝ) : chi δ ≤ 1 := chiBump.le_one
theorem chi_eq_one {δ : ℝ} (h : |δ| ≤ 1 / 6) : chi δ = 1 :=
  chiBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact h)
theorem chi_eq_zero {δ : ℝ} (h : 1 / 3 ≤ |δ|) : chi δ = 0 :=
  chiBump.zero_of_le_dist (by rw [dist_zero_right]; exact h)
theorem abs_lt_of_chi_ne {δ : ℝ} (h : chi δ ≠ 0) : |δ| < 1 / 3 := by
  by_contra h1
  exact h (chi_eq_zero (not_lt.1 h1))
theorem contDiff_chi : ContDiff ℝ 2 chi := chiBump.contDiff

theorem exists_lipschitz_chi : ∃ K : NNReal, LipschitzWith K chi :=
  ContDiff.lipschitzWith_of_hasCompactSupport (n := 2) chiBump.hasCompactSupport contDiff_chi (by norm_num)

/-- **The data of the wave argument** on the nodes of `HX D`: local tilts `δ`, unit waves `u i` with product 1, errors `μ`. Along a step the tilt
is constant and the waves are plane, up to `μ`, unless both nodes are cut off. -/
structure WaveData (D : ℝ) (δ : G → ℝ) (u : Fin 3 → G → ℂ) (μ : G → ℝ) : Prop where
  tilt : ∀ n, |δ n| ≤ 1
  unit : ∀ i n, ‖u i n‖ = 1
  prod : ∀ n, u 0 n * u 1 n * u 2 n = 1
  nonneg : ∀ n, 0 ≤ μ n
  step : ∀ n ∈ HX D, ∀ j, n + E j ∈ HX D → (chi (δ n) = 0 ∧ chi (δ (n + E j)) = 0) ∨
    (|δ (n + E j) - δ n| ≤ μ n ∧ ∀ i, ‖u i (n + E j) - zt (δ n) (i - j) * u i n‖ ≤ μ n)

/-- The waves with the cut-off. -/
def wv (δ : G → ℝ) (u : Fin 3 → G → ℂ) (i : Fin 3) (n : G) : ℂ := (chi (δ n) : ℂ) * u i n

/-- The linear forms with `ell i (E i) = 0`, `ell i (E (i+1)) = 1`, `ell i (E (i+2)) = -1`. -/
def ell (i : Fin 3) (n : G) : ℤ := ![n.2, -n.1, n.1 - n.2] i

/-- The plane wave `c·exp(iλ ell_i(n))`. -/
def plane (l : ℝ) (c : Fin 3 → ℂ) (i : Fin 3) (n : G) : ℂ := c i * Complex.exp (Complex.I * ((l * ell i n : ℝ) : ℂ))

/-- `a` changes by at most `K` in all (sum over the nodes of the hexagon that stay in it) under the shift by `t` steps `E j`. -/
def ShiftLE (a : G → ℂ) (r : ℝ) (j : Fin 3) (t : ℕ) (K : ℝ) : Prop :=
  ∑ n ∈ (HX r).filter (fun n => n + t • E j ∈ HX r), ‖a (n + t • E j) - a n‖ ≤ K

end

end E99Hoop.Lat
