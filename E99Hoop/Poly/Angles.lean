module

public import E99Hoop.Poly.Hoop

@[expose] public section

/-!
# The polygon of a bare hoop 3: the directions of the sides as one increasing sequence (Lean push HPOLY)

`IsAngles k v α`: `α : ℤ → ℝ` holds the directions of the sides, read along the polygon again and again: side `i` runs from `v i` to
`v (i + 1)` in the direction `e (α i)`, each turn `α (i + 1) - α i` lies in `(0, π)`, and `α (i + k) = α i + 2π` (one round turns by 2π, once).
The outward normal of side `i` is `e (α i - π / 2)`.
* `Hoop.exists_angles`: every bare hoop has such an `α`.
* `IsAngles.exists_normal`, `exists_normal_lt`: an outward normal at the corner `v (i + 1)` is `e (β - π / 2)` with
  `α i ≤ β ≤ α (i + 1)`; for the direction from a partner strictly between.
* `Hoop.chord_le`: `|v b - v (a + 1)| ≤ D (α b - α a)` for `a < b`.
* `Hoop.flat_run` (**N4**): sides `a, …, b` whose directions differ by at most `Δ ≤ 1` number at most `2 + D Δ / cos Δ`.
Indices are integers; `v` is taken at their classes mod `k`.
-/

open scoped EuclideanGeometry
open Real Set

namespace E99Hoop

/- ### Unit vectors -/

theorem dist_e_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := a - b)
  linarith

/-- The representative of a unit vector in `[a, a + 2π)`. -/
theorem exists_e_eq_Ico {u : ℝ²} (hu : ‖u‖ = 1) (a : ℝ) : ∃ b, a ≤ b ∧ b < a + 2 * π ∧ u = e b := by
  obtain ⟨γ, -, rfl⟩ := exists_e_eq hu
  have h1 := toIcoMod_mem_Ico two_pi_pos a γ
  refine ⟨toIcoMod two_pi_pos a γ, h1.1, h1.2, ?_⟩
  have h2 := toIcoMod_add_toIcoDiv_zsmul two_pi_pos a γ
  conv_lhs => rw [← h2]
  rw [zsmul_eq_mul, e_add_int_two_pi]

/-- The next direction: a unit vector to the left of `e a` is `e b` with `a < b < a + π`. -/
theorem exists_next {u : ℝ²} (hu : ‖u‖ = 1) {a : ℝ} (h : 0 < cross (e a) u) : ∃ b, a < b ∧ b < a + π ∧ u = e b := by
  obtain ⟨b, h1, h2, rfl⟩ := exists_e_eq_Ico hu a
  rw [cross_e_e] at h
  refine ⟨b, lt_of_le_of_ne h1 ?_, ?_, rfl⟩
  · rintro rfl
    simp at h
  · by_contra h3
    have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := b - a - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h4
    linarith

theorem inner_e_sub_half_pi (a b : ℝ) : inner ℝ (e a) (e (b - π / 2)) = Real.sin (b - a) := by
  rw [inner_e_e, show a - (b - π / 2) = π / 2 - (b - a) by ring, Real.cos_pi_div_two_sub]

/-- The normal cone between two sides with the directions `a < b < a + π`. -/
theorem exists_between {a b : ℝ} (hab : a < b) (_hb : b < a + π) {u : ℝ²} (hu : ‖u‖ = 1) (h1 : 0 ≤ inner ℝ (e a) u)
    (h2 : inner ℝ (e b) u ≤ 0) : ∃ β, a ≤ β ∧ β ≤ b ∧ u = e (β - π / 2) := by
  obtain ⟨γ, h3, h4, rfl⟩ := exists_e_eq_Ico hu (a - π / 2)
  have e1 : γ = γ + π / 2 - π / 2 := by ring
  rw [e1, inner_e_sub_half_pi] at h1 h2
  refine ⟨γ + π / 2, by linarith, ?_, by rw [← e1]⟩
  have h5 : γ + π / 2 ≤ a + π := by
    by_contra h6
    have h7 := Real.sin_neg_of_neg_of_neg_pi_lt (x := γ + π / 2 - a - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h7
    linarith
  by_contra h6
  have := Real.sin_pos_of_pos_of_lt_pi (x := γ + π / 2 - b) (by linarith) (by linarith)
  linarith

theorem exists_between_lt {a b : ℝ} (hab : a < b) (hb : b < a + π) {u : ℝ²} (hu : ‖u‖ = 1) (h1 : 0 < inner ℝ (e a) u)
    (h2 : inner ℝ (e b) u < 0) : ∃ β, a < β ∧ β < b ∧ u = e (β - π / 2) := by
  obtain ⟨β, h3, h4, rfl⟩ := exists_between hab hb hu h1.le h2.le
  rw [inner_e_sub_half_pi] at h1 h2
  refine ⟨β, lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_, rfl⟩
  · rintro rfl
    simp at h1
  · rintro rfl
    simp at h2

/-- `e t` lies between `e a` and `e b`. -/
theorem sin_smul_e (a b t : ℝ) : Real.sin (b - a) • e t = Real.sin (b - t) • e a + Real.sin (t - a) • e b := by
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.sin_sub] <;> ring

/- ### The directions of the sides -/

/-- The directions of the sides along the polygon, read again and again. -/
structure IsAngles (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) : Prop where
  dir : ∀ i : ℤ, v ((i + 1 : ℤ) : ZMod k) - v (i : ZMod k) = e (α i)
  lo : ∀ i, α i < α (i + 1)
  hi : ∀ i, α (i + 1) < α i + π
  period : ∀ i, α (i + k) = α i + 2 * π

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α : ℤ → ℝ}

theorem IsAngles.strictMono (hα : IsAngles k v α) : StrictMono α := strictMono_int_of_lt_succ hα.lo

/-- The one round of the first `k` sides: no side but those that follow a full turn has turned by `2π`. -/
theorem Hoop.angle_lt (h : Hoop A k v) {β : ℕ → ℝ} (hd : ∀ n : ℕ, v ((n : ZMod k) + 1) - v n = e (β n))
    (h2 : ∀ n, β (n + 1) < β n + π) : ∀ j < k, β j < β 0 + 2 * π := by
  intro j
  induction j with
  | zero => intro _; linarith [pi_pos]
  | succ j ih =>
    intro hj
    by_contra hcon
    have hj' := ih (by omega)
    set q := v ((j : ZMod k) + 1) with hq
    have hqA : q ∈ A := h.mem _
    have hleft : ∀ p ∈ A, 0 ≤ cross (e (β 0)) (p - q) := by
      intro p hp
      have e1 : 0 ≤ cross (e (β j)) (p - q) := by
        have h3 := h.left_nonneg j hp
        rw [show p - v j = (p - q) + (v ((j : ZMod k) + 1) - v j) by rw [hq]; abel, cross_add_right, cross_self, add_zero, hd] at h3
        exact h3
      have e2 : 0 ≤ cross (e (β (j + 1))) (p - q) := by
        have h3 := h.left_nonneg ((j + 1 : ℕ) : ZMod k) hp
        rw [hd, Nat.cast_add, Nat.cast_one] at h3
        exact h3
      have e3 := congrArg (fun x => cross x (p - q)) (sin_smul_e (β j) (β (j + 1)) (β 0 + 2 * π))
      simp only [cross_add_left, cross_smul_left, e_add_two_pi] at e3
      have s1 : 0 < Real.sin (β (j + 1) - β j) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2 j])
      have s2 : 0 ≤ Real.sin (β (j + 1) - (β 0 + 2 * π)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h2 j])
      have s3 : 0 ≤ Real.sin (β 0 + 2 * π - β j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h2 j])
      have s4 : 0 ≤ Real.sin (β (j + 1) - β j) * cross (e (β 0)) (p - q) := by rw [e3]; positivity
      exact nonneg_of_mul_nonneg_right s4 s1
    have h0 := hd 0
    rw [Nat.cast_zero, zero_add] at h0
    have h3 := hleft (v 0) (h.mem 0)
    have hq0 : q = v 0 ∨ q = v (0 + 1) := by
      by_contra hne
      rw [not_or] at hne
      have h4 := h.left 0 q hqA hne.1 hne.2
      rw [zero_add, h0, show q - v 0 = -(v 0 - q) by abel, ← neg_one_smul ℝ, cross_smul_right] at h4
      linarith
    rcases hq0 with h4 | h4
    · have h5 := h.inj h4
      have h6 : ((j + 1 : ℕ) : ZMod k) = 0 := by rw [Nat.cast_add, Nat.cast_one]; exact h5
      rw [ZMod.natCast_eq_zero_iff] at h6
      have := Nat.le_of_dvd (by omega) h6
      omega
    · have h5 := h.inj h4
      have h6 : (j : ZMod k) = 0 := add_right_cancel h5
      rw [ZMod.natCast_eq_zero_iff] at h6
      rcases Nat.eq_zero_or_pos j with h7 | h7
      · subst h7
        have := h2 0
        linarith [pi_pos]
      · have := Nat.le_of_dvd h7 h6
        omega

/-- Every bare hoop has its directions as one increasing sequence that turns by `2π` in one round. -/
theorem Hoop.exists_angles (h : Hoop A k v) : ∃ α, IsAngles k v α := by
  have hk := h.three
  -- the first sequence, on the natural numbers
  have hstep : ∀ (n : ℕ) (a : {a : ℝ // v ((n : ZMod k) + 1) - v n = e a}),
      ∃ b : {b : ℝ // v (((n + 1 : ℕ) : ZMod k) + 1) - v ((n + 1 : ℕ) : ZMod k) = e b}, a.1 < b.1 ∧ b.1 < a.1 + π := by
    rintro n ⟨a, ha⟩
    have h1 := h.turn_pos (n : ZMod k)
    rw [ha] at h1
    obtain ⟨b, h2, h3, h4⟩ := exists_next (h.norm_dir _) h1
    exact ⟨⟨b, by rw [Nat.cast_add, Nat.cast_one]; exact h4⟩, h2, h3⟩
  choose f hf1 hf2 using hstep
  obtain ⟨a0, -, ha0⟩ := exists_e_eq (h.norm_dir ((0 : ℕ) : ZMod k))
  let g : ∀ n : ℕ, {a : ℝ // v ((n : ZMod k) + 1) - v n = e a} := fun n => Nat.rec ⟨a0, ha0⟩ (fun n a => f n a) n
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, ∀ n, β n = (g n).1 := ⟨_, fun _ => rfl⟩
  have hd : ∀ n : ℕ, v ((n : ZMod k) + 1) - v n = e (β n) := fun n => by rw [hβ]; exact (g n).2
  have h1 : ∀ n, β n < β (n + 1) := fun n => by rw [hβ, hβ]; exact hf1 n (g n)
  have h2 : ∀ n, β (n + 1) < β n + π := fun n => by rw [hβ, hβ]; exact hf2 n (g n)
  have hmono : StrictMono β := strictMono_nat_of_lt_succ h1
  -- one round
  have hround : β k = β 0 + 2 * π := by
    have h3 : e (β k) = e (β 0) := by rw [← hd, ← hd]; simp
    obtain ⟨n, hn⟩ : ∃ n : ℤ, β k - β 0 = n * (2 * π) := by
      have h4 : Real.cos (β k - β 0) = 1 := by rw [← inner_e_e, h3, real_inner_self_eq_norm_sq, norm_e, one_pow]
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h4
      exact ⟨n, hn.symm⟩
    have h5 : β 0 < β k := hmono (by omega)
    have h6 : β k < β 0 + 3 * π := by
      have h7 := h.angle_lt hd h2 (k - 1) (by omega)
      have h8 := h2 (k - 1)
      rw [show k - 1 + 1 = k by omega] at h8
      linarith
    have hpi := pi_pos
    have h9 : (0 : ℝ) < n := by
      by_contra h10
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h10) (by positivity : 0 ≤ 2 * π)
      linarith
    have h10 : (n : ℝ) < 2 := by
      by_contra h11
      have := mul_le_mul_of_nonneg_right (not_lt.1 h11) (by positivity : 0 ≤ 2 * π)
      linarith
    have h11 : n = 1 := by
      have a1 : 0 < n := by exact_mod_cast h9
      have a2 : n < 2 := by exact_mod_cast h10
      omega
    rw [h11, Int.cast_one, one_mul] at hn
    linarith
  -- both ways, on the integers
  have hk0 : (k : ℤ) ≠ 0 := by omega
  obtain ⟨α, hα⟩ : ∃ α : ℤ → ℝ, ∀ i, α i = β (i % k).toNat + 2 * π * ((i / k : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hα1 : ∀ (q : ℤ) (r : ℕ), r < k → α (r + k * q) = β r + 2 * π * q := by
    intro q r hr
    rw [hα, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hk0, Int.emod_eq_of_lt (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.toNat_natCast, zero_add]
  have hα2 : ∀ (q : ℤ) (r : ℕ), r ≤ k → α (r + k * q) = β r + 2 * π * q := by
    intro q r hr
    rcases hr.lt_or_eq with hr | rfl
    · exact hα1 q r hr
    · have h3 := hα1 (q + 1) 0 (by omega)
      rw [show ((0 : ℕ) : ℤ) + (r : ℤ) * (q + 1) = r + r * q by push_cast; ring] at h3
      rw [h3, hround]
      push_cast
      ring
  have hrep : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < k ∧ i = r + k * q := by
    intro i
    have h3 := Int.emod_nonneg i hk0
    have h4 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < k)
    refine ⟨i / k, (i % k).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h3]
    exact (Int.emod_add_mul_ediv i k).symm
  have hsucc : ∀ (q : ℤ) (r : ℕ), r < k → α (r + k * q + 1) = β (r + 1) + 2 * π * q := by
    intro q r hr
    rw [← hα2 q (r + 1) hr]
    congr 1
    push_cast
    ring
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    have h3 : ((r + k * q : ℤ) : ZMod k) = r := by push_cast; simp
    rw [Int.cast_add, Int.cast_one, h3, hd, hα1 q r hr, show 2 * π * (q : ℝ) = q * (2 * π) by ring, e_add_int_two_pi]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hsucc q r hr, hα1 q r hr]
    linarith [h1 r]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hsucc q r hr, hα1 q r hr]
    linarith [h2 r]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [show (r + k * q + k : ℤ) = r + k * (q + 1) by ring, hα1 _ r hr, hα1 _ r hr]
    push_cast
    ring

/- ### Normals at a corner -/

/-- An outward normal at the corner between the sides `i` and `i + 1`. -/
theorem IsAngles.exists_normal (hα : IsAngles k v α) (i : ℤ) {u : ℝ²} (hu : ‖u‖ = 1)
    (h1 : inner ℝ (v (i : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u ≤ 0)
    (h2 : inner ℝ (v ((i + 1 + 1 : ℤ) : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u ≤ 0) :
    ∃ β, α i ≤ β ∧ β ≤ α (i + 1) ∧ u = e (β - π / 2) := by
  refine exists_between (hα.lo i) (hα.hi i) hu ?_ (by rw [← hα.dir]; exact h2)
  rw [← hα.dir, ← neg_sub, inner_neg_left]
  linarith

theorem IsAngles.exists_normal_lt (hα : IsAngles k v α) (i : ℤ) {u : ℝ²} (hu : ‖u‖ = 1)
    (h1 : inner ℝ (v (i : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u < 0)
    (h2 : inner ℝ (v ((i + 1 + 1 : ℤ) : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u < 0) :
    ∃ β, α i < β ∧ β < α (i + 1) ∧ u = e (β - π / 2) := by
  refine exists_between_lt (hα.lo i) (hα.hi i) hu ?_ (by rw [← hα.dir]; exact h2)
  rw [← hα.dir, ← neg_sub, inner_neg_left]
  linarith

theorem Hoop.ne_succ_int (h : Hoop A k v) (i : ℤ) : v (i : ZMod k) ≠ v ((i + 1 : ℤ) : ZMod k) := by
  rw [Int.cast_add, Int.cast_one]
  exact h.ne_succ _

/-- (P1) with angles: the corner between the sides `i`, `i + 1` has a partner `p`, and the direction from `p` lies strictly between
the two outward normals. -/
theorem Hoop.exists_partner (h : Hoop A k v) (hα : IsAngles k v α) (i : ℤ) :
    ∃ p ∈ A, ∃ β, α i < β ∧ β < α (i + 1) ∧
      v ((i + 1 : ℤ) : ZMod k) - p = Metric.diam (A : Set ℝ²) • e (β - π / 2) := by
  obtain ⟨p, hp, hd⟩ := h.partner ((i + 1 : ℤ) : ZMod k)
  have hD : 0 < Metric.diam (A : Set ℝ²) := by linarith [h.one_le_diam]
  set c := v ((i + 1 : ℤ) : ZMod k) with hc
  have hu : ‖(Metric.diam (A : Set ℝ²))⁻¹ • (c - p)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hd, norm_inv, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']
  have hin : ∀ x ∈ A, x ≠ c → inner ℝ (x - c) ((Metric.diam (A : Set ℝ²))⁻¹ • (c - p)) < 0 := by
    intro x hx hne
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hD) (h.partner_inner_neg hp hd (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hne)
  obtain ⟨β, h1, h2, h3⟩ := hα.exists_normal_lt i hu (hin _ (h.mem _) (h.ne_succ_int i))
    (hin _ (h.mem _) (h.ne_succ_int (i + 1)).symm)
  refine ⟨p, hp, β, h1, h2, ?_⟩
  rw [← h3, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]

/- ### N4 -/

/-- A run of `n` sides from the corner `v c`, seen in a direction `u`. -/
theorem IsAngles.le_inner_chord (hα : IsAngles k v α) (u : ℝ²) (m : ℝ) (c : ℤ) (n : ℕ)
    (h : ∀ i, c ≤ i → i < c + n → m ≤ inner ℝ (e (α i)) u) :
    n * m ≤ inner ℝ (v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i h2 h3 => h i h2 (by push_cast; omega)
    have h2 := h (c + n) (by omega) (by push_cast; omega)
    rw [← hα.dir, inner_sub_left] at h2
    rw [inner_sub_left] at h1 ⊢
    rw [show (c + (n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring]
    push_cast at h1 h2 ⊢
    linarith

/-- The chord between two corners is at most `D` times the turning: no optimality is used. -/
theorem Hoop.chord_le (h : Hoop A k v) (hα : IsAngles k v α) {a b : ℤ} (hab : a < b) :
    ‖v (b : ZMod k) - v ((a + 1 : ℤ) : ZMod k)‖ ≤ Metric.diam (A : Set ℝ²) * (α b - α a) := by
  set D := Metric.diam (A : Set ℝ²) with hD
  have hD1 : 1 ≤ D := h.one_le_diam
  obtain ⟨p, hp, β, h1, h2, h3⟩ := h.exists_partner hα a
  obtain ⟨p', hp', β', h1', h2', h3'⟩ := h.exists_partner hα (b - 1)
  rw [sub_add_cancel] at h2' h3'
  set c := v ((a + 1 : ℤ) : ZMod k)
  set c' := v (b : ZMod k)
  have hdist : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ^ 2 ≤ D ^ 2 := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hn : ∀ γ : ℝ, ‖D • e γ‖ ^ 2 = D ^ 2 := by
    intro γ
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, sq_abs]
  have k1 := hdist c' (h.mem _) p hp
  rw [show c' - p = (c' - c) + (c - p) by abel, norm_add_sq_real, h3, hn] at k1
  have k2 := hdist c (h.mem _) p' hp'
  rw [show c - p' = -(c' - c) + (c' - p') by abel, norm_add_sq_real, h3', hn, norm_neg, inner_neg_left] at k2
  have k3 : ‖c' - c‖ ^ 2 ≤ inner ℝ (c' - c) (D • (e (β' - π / 2) - e (β - π / 2))) := by
    rw [smul_sub, inner_sub_right]
    linarith
  have k4 := k3.trans (real_inner_le_norm _ _)
  have k5 : ‖D • (e (β' - π / 2) - e (β - π / 2))‖ ≤ D * (α b - α a) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine mul_le_mul_of_nonneg_left ((dist_e_le _ _).trans ?_) (by linarith)
    have m1 : α (a + 1) ≤ α b := hα.strictMono.monotone (by omega)
    have m2 : α a ≤ α (b - 1) := hα.strictMono.monotone (by omega)
    rw [abs_le]
    constructor <;> linarith
  rcases (norm_nonneg (c' - c)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (norm_nonneg _).trans k5
  · rw [sq] at k4
    exact (le_of_mul_le_mul_left k4 h0).trans k5

/-- **N4 (flat runs).** The sides `a, …, b`, with directions that differ by at most `Δ ≤ 1`, number at most `2 + D Δ / cos Δ`. -/
theorem Hoop.flat_run (h : Hoop A k v) (hα : IsAngles k v α) {a b : ℤ} (hab : a ≤ b) {Δ : ℝ} (hΔ : Δ ≤ 1)
    (hr : α b - α a ≤ Δ) : (b : ℝ) - a + 1 ≤ 2 + Metric.diam (A : Set ℝ²) * Δ / Real.cos Δ := by
  have hΔ0 : 0 ≤ Δ := by linarith [hα.strictMono.monotone hab]
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hD : 1 ≤ Metric.diam (A : Set ℝ²) := h.one_le_diam
  rcases hab.eq_or_lt with rfl | hlt
  · have : 0 ≤ Metric.diam (A : Set ℝ²) * Δ / Real.cos Δ := by positivity
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + 1 + n := ⟨(b - (a + 1)).toNat, by omega⟩
  have h1 := h.chord_le hα hlt
  have h2 := hα.le_inner_chord (e (α a)) (Real.cos Δ) (a + 1) n fun i h3 h4 => by
    rw [inner_e_e]
    have m1 : α a ≤ α i := hα.strictMono.monotone (by omega)
    have m2 : α i ≤ α b := hα.strictMono.monotone (by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [← hn] at h2
  have h3 := real_inner_le_norm (v (b : ZMod k) - v ((a + 1 : ℤ) : ZMod k)) (e (α a))
  rw [norm_e, mul_one] at h3
  have h4 : (n : ℝ) * Real.cos Δ ≤ Metric.diam (A : Set ℝ²) * Δ :=
    h2.trans (h3.trans (h1.trans (mul_le_mul_of_nonneg_left hr (by linarith))))
  have h5 : (n : ℝ) ≤ Metric.diam (A : Set ℝ²) * Δ / Real.cos Δ := (le_div_iff₀ hcos).2 h4
  have h6 : (b : ℝ) = a + 1 + n := by exact_mod_cast hn
  linarith

end E99Hoop
