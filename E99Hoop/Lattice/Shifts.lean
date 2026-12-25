module

public import E99Hoop.Lattice.Statements

@[expose] public section

/-!
# One lattice on a clean disk: sums of shifts on the grid (Lean push HD2, task D)

Elementary finite sums over the nodes of a hexagon.

- `Dh a r h`: the sum of `|a(n+h) - a(n)|` over the nodes `n` of `HX r` with `n + h` in `HX r`; `ShiftLE a r j t K` says `Dh a r (t E_j) ≤ K`.
- `transport`: if every node of `S` comes into `S'` by one of finitely many shifts, then the sum of `|a - A|` over `S` is at most
  the number of shifts times (the largest `Dh` plus the sum over `S'`).
- `box`: on a box a function that hardly changes along both axes is nearly one of its values.

The theorems `nearConst : NearConst` and `carry : Carry` are in `Shifts2.lean`.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- The change of `a` under the shift `h`, summed over the nodes of the hexagon that stay in it. -/
def Dh (a : G → ℂ) (r : ℝ) (h : G) : ℝ := ∑ n ∈ (HX r).filter (fun n => n + h ∈ HX r), ‖a (n + h) - a n‖

theorem Dh_nonneg (a : G → ℂ) (r : ℝ) (h : G) : 0 ≤ Dh a r h := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem shiftLE_iff {a : G → ℂ} {r : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} : ShiftLE a r j t K ↔ Dh a r ((t : ℤ) • E j) ≤ K := by
  rw [ShiftLE, Dh, natCast_zsmul]

theorem Dh_neg_le (a : G → ℂ) (r : ℝ) (h : G) : Dh a r (-h) ≤ Dh a r h := by
  rw [Dh, Dh]
  have key : ∑ n ∈ (HX r).filter (fun n => n + -h ∈ HX r), ‖a (n + -h) - a n‖
      = ∑ m ∈ ((HX r).filter (fun n => n + -h ∈ HX r)).image (fun n => n + -h), ‖a (m + h) - a m‖ := by
    rw [Finset.sum_image (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_add_cancel_right, norm_sub_rev]
  rw [key]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.2, by rw [neg_add_cancel_right]; exact hn.1⟩

/-- Two shifts one after the other, when the place between stays in the hexagon. -/
theorem Dh_add (a : G → ℂ) (r : ℝ) (h g : G) (hb : ∀ n ∈ HX r, n + (h + g) ∈ HX r → n + h ∈ HX r) :
    Dh a r (h + g) ≤ Dh a r h + Dh a r g := by
  set F := (HX r).filter (fun n => n + (h + g) ∈ HX r) with hF
  have h1 : ∑ n ∈ F, ‖a (n + h) - a n‖ ≤ Dh a r h := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [hF, Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hn.1, hb n hn.1 hn.2⟩
  have h2 : ∑ n ∈ F, ‖a (n + h + g) - a (n + h)‖ ≤ Dh a r g := by
    rw [← Finset.sum_image (s := F) (g := fun n => n + h) (f := fun m => ‖a (m + g) - a m‖) (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [hF, Finset.mem_filter] at hn
    refine Finset.mem_filter.2 ⟨hb n hn.1 hn.2, ?_⟩
    rw [add_assoc]
    exact hn.2
  have h3 : Dh a r (h + g) ≤ ∑ n ∈ F, (‖a (n + h) - a n‖ + ‖a (n + h + g) - a (n + h)‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← add_assoc]
    calc ‖a (n + h + g) - a n‖ = ‖(a (n + h) - a n) + (a (n + h + g) - a (n + h))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [Finset.sum_add_distrib] at h3
  linarith

theorem Dh_zero (a : G → ℂ) (r : ℝ) : Dh a r 0 = 0 := by
  rw [Dh]
  exact Finset.sum_eq_zero fun n _ => by simp

/-- Multiples of a shift along one direction. -/
theorem Dh_nat_mul {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hq : 0 ≤ q) (h : Dh a r (q • E j) ≤ K) (m : ℕ) :
    Dh a r (((m : ℤ) * q) • E j) ≤ m * K := by
  induction m with
  | zero => simp [Dh_zero]
  | succ m ih =>
    have e1 : (((m + 1 : ℕ) : ℤ) * q) • E j = ((m : ℤ) * q) • E j + q • E j := by
      rw [← add_smul]; congr 1; push_cast; ring
    have h1 := Dh_add a r (((m : ℤ) * q) • E j) (q • E j) (by
      intro n hn hn'
      rw [← e1] at hn'
      refine HX_between hn hn' (by positivity) ?_
      push_cast
      linarith)
    rw [e1]
    push_cast
    linarith

theorem Dh_int_mul {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hK : 0 ≤ K) (hq : 0 ≤ q) (h : Dh a r (q • E j) ≤ K) {M : ℕ} {s : ℤ}
    (hs : s ∈ Finset.Icc (-(M : ℤ)) M) : Dh a r ((s * q) • E j) ≤ M * K := by
  rw [Finset.mem_Icc] at hs
  have hM : ∀ m : ℕ, (m : ℤ) ≤ M → (m : ℝ) * K ≤ M * K := fun m hm =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hK
  rcases le_total 0 s with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact (Dh_nat_mul hq h m).trans (hM m hs.2)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have hs' : s = -(m : ℤ) := by linarith
    subst hs'
    rw [neg_mul, neg_smul]
    exact (Dh_neg_le _ _ _).trans ((Dh_nat_mul hq h m).trans (hM m (by linarith [hs.1])))

/-- Shifts along `E j` in both senses. -/
theorem Dh_int {a : G → ℂ} {r K L : ℝ} {j : Fin 3} (h : ∀ t : ℕ, (t : ℝ) ≤ L → ShiftLE a r j t K) {s : ℤ} (hs : |(s : ℝ)| ≤ L) :
    Dh a r (s • E j) ≤ K := by
  rcases le_total 0 s with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact shiftLE_iff.1 (h m (by simpa using hs))
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have hs' : s = -(m : ℤ) := by linarith
    subst hs'
    rw [neg_smul]
    exact (Dh_neg_le _ _ _).trans (shiftLE_iff.1 (h m (by simpa using hs)))

/-- **Transport.** -/
theorem transport {a : G → ℂ} {r B : ℝ} {S S' : Finset G} (T : Finset ℤ) (h : ℤ → G) (A : ℂ) (hS : S ⊆ HX r) (hS' : S' ⊆ HX r)
    (hB : ∀ s ∈ T, Dh a r (h s) ≤ B) (hT : ∀ n ∈ S, ∃ s ∈ T, n + h s ∈ S') :
    ∑ n ∈ S, ‖a n - A‖ ≤ T.card * (B + ∑ n ∈ S', ‖a n - A‖) := by
  have h1 : ∑ n ∈ S, ‖a n - A‖ ≤ ∑ n ∈ S, ∑ s ∈ T, if n + h s ∈ S' then ‖a n - A‖ else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨s, hs, hs'⟩ := hT n hn
    have := Finset.single_le_sum (f := fun s => if n + h s ∈ S' then ‖a n - A‖ else 0)
      (fun s _ => by positivity) hs
    simpa [hs'] using this
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
  rw [← Finset.sum_filter]
  have h2 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a n - A‖
      ≤ ∑ n ∈ S.filter (fun n => n + h s ∈ S'), (‖a (n + h s) - a n‖ + ‖a (n + h s) - A‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    calc ‖a n - A‖ = ‖(a (n + h s) - A) - (a (n + h s) - a n)‖ := by congr 1; ring
      _ ≤ ‖a (n + h s) - A‖ + ‖a (n + h s) - a n‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a (n + h s) - a n‖ ≤ Dh a r (h s) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hS hn.1, hS' hn.2⟩
  have h4 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a (n + h s) - A‖ ≤ ∑ n ∈ S', ‖a n - A‖ := by
    rw [← Finset.sum_image (s := S.filter (fun n => n + h s ∈ S')) (g := fun n => n + h s) (f := fun m => ‖a m - A‖)
      (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    exact (Finset.mem_filter.1 hn).2
  linarith [hB s hs]

/-- Steps of length `q` come within `q` of any target. -/
theorem exists_step {q : ℤ} (hq : 0 < q) {M : ℕ} {x y : ℤ} (h : |((y - x : ℤ) : ℝ)| ≤ M * q) :
    ∃ s ∈ Finset.Icc (-(M : ℤ)) M, |((x + s * q : ℤ) : ℝ) - y| ≤ q := by
  have h' : |y - x| ≤ M * q := by exact_mod_cast h
  rw [abs_le] at h'
  have h1 := Int.emod_add_mul_ediv (y - x) q
  have h2 := Int.emod_nonneg (y - x) hq.ne'
  have h3 := Int.emod_lt_of_pos (y - x) hq
  set s := (y - x) / q
  refine ⟨s, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · by_contra hc
    have : s + 1 ≤ -(M : ℤ) := by omega
    nlinarith
  · by_contra hc
    have : (M : ℤ) + 1 ≤ s := by omega
    nlinarith
  · have : |x + s * q - y| ≤ q := by
      rw [abs_le]
      constructor <;> nlinarith
    exact_mod_cast this

/-- One line average in a box: all pairs on a line along `E j`. -/
theorem line_pairs {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hq : 0 ≤ q) {P : Finset G} (hP : P ⊆ HX r)
    (hD : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E j) ≤ K) (c : G → ℤ) (hc : ∀ n ∈ P, c n ∈ Finset.Icc (-q) q)
    (hm : ∀ n ∈ P, ∀ x ∈ Finset.Icc (-q) q, n + (x - c n) • E j ∈ P) :
    ∑ n ∈ P, ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖ ≤ (4 * q + 1) * K := by
  have h1 : ∀ n ∈ P, ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖
      ≤ ∑ s ∈ Finset.Icc (-(2 * q)) (2 * q), if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0 := by
    intro n hn
    have e1 : ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖
        = ∑ x ∈ Finset.Icc (-q) q, (fun s : ℤ => if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) (x - c n) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only
      rw [if_pos (hP (hm n hn x hx))]
    rw [e1, ← Finset.sum_image (s := Finset.Icc (-q) q) (g := fun x => x - c n)
      (f := fun s : ℤ => if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) (fun _ _ _ _ hab => sub_left_injective hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    have := hc n hn
    rw [Finset.mem_Icc] at *
    constructor <;> linarith [hx.1, hx.2, this.1, this.2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), (∑ n ∈ P, if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) ≤ K := by
    intro s hs
    refine le_trans ?_ (hD s hs)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hP hn.1, hn.2⟩
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Int.card_Icc]
  congr 1
  have : ((2 * q + 1 - -(2 * q)).toNat : ℤ) = 4 * q + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
  exact_mod_cast this

/-- The box of the nodes with both coordinates at most `q`. -/
def Bx (q : ℤ) : Finset G := Finset.Icc (-q) q ×ˢ Finset.Icc (-q) q

theorem mem_Bx {q : ℤ} {n : G} : n ∈ Bx q ↔ (|(n.1 : ℝ)| ≤ q ∧ |(n.2 : ℝ)| ≤ q) := by
  rw [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ← abs_le, ← abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **The box.** -/
theorem box {a : G → ℂ} {r K : ℝ} {q : ℤ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hP : Bx q ⊆ HX r)
    (h0 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E 0) ≤ K) (h1 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E 1) ≤ K) :
    ∃ A : ℂ, ∑ n ∈ Bx q, ‖a n - A‖ ≤ 4 * K := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : ((Finset.Icc (-q) q).card : ℝ) = 2 * q + 1 := by
    rw [Int.card_Icc]
    have : ((q + 1 - -q).toNat : ℤ) = 2 * q + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have x0 : ∀ (n : G) (x : ℤ), n + (x - n.1) • E 0 = (x, n.2) := by
    intro n x
    ext <;> simp
  have x1 : ∀ (n : G) (x : ℤ), n + (x - n.2) • E 1 = (n.1, x) := by
    intro n x
    ext <;> simp
  have hX := line_pairs hq hP h0 (fun n => n.1) (fun n hn => (Finset.mem_product.1 hn).1)
    (fun n hn x hx => by rw [x0]; exact Finset.mem_product.2 ⟨hx, (Finset.mem_product.1 hn).2⟩)
  have hY := line_pairs hq hP h1 (fun n => n.2) (fun n hn => (Finset.mem_product.1 hn).2)
    (fun n hn x hx => by rw [x1]; exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hn).1, hx⟩)
  simp only [x0] at hX
  simp only [x1] at hY
  have hS : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a n - a p‖ ≤ ∑ p ∈ Bx q, 4 * K := by
    have s1 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a n - a p‖
        ≤ ∑ p ∈ Bx q, ∑ n ∈ Bx q, (‖a (p.1, n.2) - a n‖ + ‖a (p.1, n.2) - a p‖) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun n _ => ?_
      calc ‖a n - a p‖ = ‖(a (p.1, n.2) - a p) - (a (p.1, n.2) - a n)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have s2 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a (p.1, n.2) - a n‖
        = (2 * q + 1) * ∑ n ∈ Bx q, ∑ x ∈ Finset.Icc (-q) q, ‖a (x, n.2) - a n‖ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Bx, Finset.sum_product, ← hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    have s3 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a (p.1, n.2) - a p‖
        = (2 * q + 1) * ∑ p ∈ Bx q, ∑ y ∈ Finset.Icc (-q) q, ‖a (p.1, y) - a p‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Bx, Finset.sum_product_right, ← hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    simp only [Finset.sum_add_distrib] at s1
    rw [s2, s3] at s1
    have s4 : ∑ p ∈ Bx q, 4 * K = (2 * q + 1) * ((2 * q + 1) * (4 * K)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Bx, Finset.card_product, Nat.cast_mul, hN]
      ring
    rw [s4]
    have hp : (0 : ℝ) ≤ 2 * q + 1 := by linarith
    have t1 := mul_le_mul_of_nonneg_left (add_le_add hX hY) hp
    have t2 : (4 * (q : ℝ) + 1) * K + (4 * q + 1) * K ≤ (2 * q + 1) * (4 * K) := by nlinarith
    have t3 := mul_le_mul_of_nonneg_left t2 hp
    linarith
  have hne : (Bx q).Nonempty := ⟨(0, 0), mem_Bx.2 (by simpa using hq')⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le hne hS
  exact ⟨a p, hp⟩

end

end E99Hoop.Lat
