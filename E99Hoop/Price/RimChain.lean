module

public import E99Hoop.Price.RimSides
public import E99Hoop.Interfaces.Wave

@[expose] public section

/-!
# The rim over a window is one chain (Lean push HPRICE)

`Window.chain`: the sides `(v i, v (i + 1))` of the hull with position in `[-B, B]` along which the position decreases (the upper boundary, by `RimSides.lean`) form one
finite set of pairs `R`, in number at most the number of sides of the hull, and for a wave function the sum over `R` is at most `C/ζ` if these sides keep the distance `ζ`
from the rows of the frame.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α : ℤ → ℝ}

/-- A nonempty finite set of integers that contains everything between two of its elements is an interval. -/
theorem exists_Icc_eq (J : Finset ℤ) (hJ : J.Nonempty) (hc : ∀ a ∈ J, ∀ b ∈ J, ∀ i, a ≤ i → i ≤ b → i ∈ J) : ∃ a b, a ≤ b ∧ J = Finset.Icc a b := by
  refine ⟨J.min' hJ, J.max' hJ, J.min'_le _ (J.max'_mem hJ), ?_⟩
  ext i
  rw [Finset.mem_Icc]
  exact ⟨fun h => ⟨J.min'_le _ h, J.le_max' _ h⟩, fun h => hc _ (J.min'_mem hJ) _ (J.max'_mem hJ) i h.1 h.2⟩

theorem _root_.E99Hoop.IsAngles.hp_succ_eq (hα : IsAngles k v α) (i : ℤ) : v ((i : ZMod k) + 1) = v (i : ZMod k) + e (α i) := by
  have := hα.dir i
  push_cast at this
  rw [← this]
  abel

theorem _root_.E99Hoop.IsAngles.hp_pos_succ (hα : IsAngles k v α) (z₀ : ℝ²) (φ : ℝ) (i : ℤ) :
    pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) = pos z₀ φ (v (i : ZMod k)) + Real.cos (α i - φ) := by
  push_cast
  rw [hα.hp_succ_eq, pos_add_e]

/-- **The chain of the upper sides.** -/
theorem exists_chain (h : Hoop A k v) (z₀ : ℝ²) (φ B : ℝ) : ∃ R : Finset (ℝ² × ℝ²),
    (∀ e' : ℝ² × ℝ², e' ∈ R ↔ ∃ i : ZMod k, e' = (v i, v (i + 1)) ∧ pos z₀ φ (v (i + 1)) < pos z₀ φ (v i) ∧ pos z₀ φ (v i) ≤ B ∧ -B ≤ pos z₀ φ (v (i + 1))) ∧
    ∀ {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C ζ : ℝ}, Wave θ o Φ P C → 0 < ζ →
      (∀ (i : ZMod k) (β : ℝ), v (i + 1) = v i + e β → (v i, v (i + 1)) ∈ R → ζ ≤ tiltDist β θ) → |∑ e' ∈ R, Φ e'.1 e'.2| ≤ C / ζ := by
  classical
  obtain ⟨α, hα⟩ := h.exists_angles
  have hπ := Real.pi_pos
  have hk : 0 < k := by have := h.three; omega
  haveI := h.neZero
  set u := φ + π / 2 with hu
  obtain ⟨m, n, -, hnk, hmn, -⟩ := exists_run hα.strictMono hα.period (a := u) (b := u + π) (by linarith) (by linarith)
  -- on `[m, n)` the position decreases weakly
  have hcos : ∀ i, m ≤ i → i < n → Real.cos (α i - φ) ≤ 0 := by
    intro i h1 h2
    obtain ⟨h3, h4⟩ := (hmn i).2 ⟨h1, h2⟩
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos' : ∀ i, m ≤ i → i < n → u < α i → Real.cos (α i - φ) < 0 := by
    intro i h1 h2 h5
    obtain ⟨h3, h4⟩ := (hmn i).2 ⟨h1, h2⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hdec : ∀ i j : ℤ, m ≤ i → i ≤ j → j ≤ n → pos z₀ φ (v (j : ZMod k)) ≤ pos z₀ φ (v (i : ZMod k)) := by
    intro i j h1 h2
    induction j, h2 using Int.leInduction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro h3
      rw [hα.hp_pos_succ]
      linarith [ih (by omega), hcos j (by omega) (by omega)]
  set J : Finset ℤ := (Finset.Ico m n).filter fun i => u < α i ∧ pos z₀ φ (v (i : ZMod k)) ≤ B ∧ -B ≤ pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) with hJ
  have mJ : ∀ {i}, i ∈ J ↔ (m ≤ i ∧ i < n) ∧ u < α i ∧ pos z₀ φ (v (i : ZMod k)) ≤ B ∧ -B ≤ pos z₀ φ (v ((i + 1 : ℤ) : ZMod k)) := by
    intro i
    rw [hJ, Finset.mem_filter, Finset.mem_Ico]
  have hstrict : ∀ i ∈ J, ∀ j ∈ J, i < j → pos z₀ φ (v (j : ZMod k)) < pos z₀ φ (v (i : ZMod k)) := by
    intro i hi j hj hij
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := mJ.1 hi
    have h4 := hdec (i + 1) j (by omega) (by omega) (mJ.1 hj).1.2.le
    rw [hα.hp_pos_succ] at h4
    linarith [hcos' i h1 h2 h3]
  let f : ℤ → ℝ² × ℝ² := fun i => (v (i : ZMod k), v ((i : ZMod k) + 1))
  have hinj : Set.InjOn f J := by
    intro i hi j hj hij
    have h1 : v (i : ZMod k) = v (j : ZMod k) := congrArg Prod.fst hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := hstrict i hi j hj h2
      rw [h1] at this
      exact absurd this (lt_irrefl _)
    · exact h2
    · have := hstrict j hj i hi h2
      rw [h1] at this
      exact absurd this (lt_irrefl _)
  refine ⟨J.image f, fun e' => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mJ.1 hi
      have h6 := hα.hp_pos_succ z₀ φ i
      push_cast at h5 h6
      exact ⟨i, rfl, by linarith [hcos' i h1 h2 h3], h4, h5⟩
    · rintro ⟨i, rfl, h1, h2, h3⟩
      -- lift the side to the right turn
      obtain ⟨n₀, rfl⟩ := ZMod.intCast_surjective i
      have h4 := hα.hp_pos_succ z₀ φ n₀
      push_cast at h4
      obtain ⟨l, h5, h6⟩ := exists_turn_of_cos_neg (x := α n₀ - φ) (by linarith)
      have h7 := shift_int hα.period n₀ l
      have h8 : ((n₀ + k * l : ℤ) : ZMod k) = (n₀ : ZMod k) := by
        push_cast
        rw [ZMod.natCast_self, zero_mul, add_zero]
      have h9 := (hmn (n₀ + k * l)).1 ⟨by rw [h7]; linarith, by rw [h7]; linarith⟩
      refine ⟨n₀ + k * l, mJ.2 ⟨h9, by rw [h7]; linarith, by rw [h8]; exact h2, ?_⟩, ?_⟩
      · rw [Int.cast_add, h8]
        simpa using h3
      · simp only [f, h8]
  · intro θ o Φ P C ζ hw hζ hsides
    rw [Finset.sum_image hinj]
    rcases J.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty, abs_zero]
      exact div_nonneg ((abs_nonneg _).trans (hw.bdd 0 0 (by simp))) hζ.le
    obtain ⟨a, b, hab, hJab⟩ := exists_Icc_eq J hne fun a ha b hb i hai hib => by
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mJ.1 ha
      obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := mJ.1 hb
      exact mJ.2 ⟨⟨by omega, by omega⟩, h3.trans_le (hα.strictMono.monotone hai), (hdec a i h1 hai (by omega)).trans h4,
        h5'.trans (hdec (i + 1) (b + 1) (by omega) (by omega) (by omega))⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, b + 1 = a + N := ⟨(b + 1 - a).toNat, by omega⟩
    have hmem : ∀ j : ℕ, j < N → a + j ∈ J := by
      intro j hj
      rw [hJab, Finset.mem_Icc]
      omega
    have hsum : ∑ i ∈ J, Φ (f i).1 (f i).2 = ∑ j ∈ Finset.range N, Φ (v ((a + j : ℤ) : ZMod k)) (v ((a + (j + 1 : ℕ) : ℤ) : ZMod k)) := by
      refine (Finset.sum_bij (fun (j : ℕ) _ => a + (j : ℤ)) (fun j hj => hmem j (Finset.mem_range.1 hj)) (fun i _ j _ hij => by omega)
        (fun i hi => ?_) fun j _ => ?_).symm
      · rw [hJab, Finset.mem_Icc] at hi
        exact ⟨(i - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      · simp only [f]
        push_cast
        rw [add_assoc]
    rw [hsum]
    have hch := hw.chain (fun j => v ((a + j : ℤ) : ZMod k)) (fun j => α (a + j)) N ζ hζ (fun j _ => ?_)
      (fun i j hij _ => hα.strictMono.monotone (by omega)) (fun j hj => ?_) (fun j hj => ?_) fun _ => 1
    · simpa using hch
    · have h1 := hα.hp_succ_eq (a + j)
      push_cast at h1 ⊢
      rw [← h1, add_assoc]
    · have h1 := (mJ.1 (hmem j hj)).1
      have h2 := (mJ.1 (hmem 0 (by omega))).1
      have h3 : a + (j : ℤ) ≤ a + k := by push_cast at h2; omega
      have h4 := hα.strictMono.monotone h3
      rw [hα.period] at h4
      simpa using h4
    · refine hsides ((a + j : ℤ) : ZMod k) _ (hα.hp_succ_eq _) (Finset.mem_image.2 ⟨a + j, hmem j hj, rfl⟩)

end E99Hoop.Price
