module

public import E99Hoop.Corner.Glue

@[expose] public section

/-!
# E99Hoop, Proposition 1.31, piece GLUE: new points of different blocks, and the new set (Lean push HCORNER)

* `near_sep`: two blocks whose normals differ by little: compare the coordinates along the first side.
* `far_sep`: two blocks whose normals differ by more: their places are far apart.
* `exists_newSet`: the kept points and all new points together, with their number and 1-separated.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition)

namespace E99Hoop.Corner.Glue

open E99Hoop.SecOne E99Hoop.Close

noncomputable section

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

theorem advance (w : Walk X o R ε v φ) {ψ : ℝ} (hψ1 : ψ ≤ 1) (i : ℕ) :
    ∀ n : ℕ, φ (i + n) - φ i ≤ ψ → n * Real.cos ψ ≤ inner ℝ (J (e (φ i))) (v (i + n) - v i) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h0 : φ (i + n) ≤ φ (i + (n + 1)) := w.mono (by omega)
    have h1 := ih (by linarith)
    have h2 : 0 ≤ φ (i + n) - φ i := sub_nonneg.2 (w.mono (by omega))
    have h3 : Real.cos ψ ≤ Real.cos (φ (i + n) - φ i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three]) (by linarith)
    have h4 : v (i + (n + 1)) - v i = (v (i + n) - v i) + J (e (φ (i + n))) := by
      rw [← w.dir (i + n), ← add_assoc]
      abel
    rw [h4, inner_add_right, inner_J_J_e]
    push_cast
    linarith

theorem near_sep (w : Walk X o R ε v φ) {B : ℕ} {ψ : ℝ} (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10) {i i' : ℕ}
    (hi : i + B ≤ i') (hd : φ i' - φ i ≤ ψ) {c c' : ℝ × ℝ} (hc : c.1 ≤ B - 3) (h3 : 3 ≤ c'.1) (hy : 0 ≤ c'.2) :
    1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  obtain ⟨n, rfl⟩ : ∃ n, i' = i + n := ⟨i' - i, by omega⟩
  have hn : (B : ℝ) ≤ n := by exact_mod_cast (by omega : B ≤ n)
  have h1 := advance w hψ1 i n hd
  have h2 : 0 ≤ φ (i + n) - φ i := sub_nonneg.2 (w.mono (by omega))
  have h5 : Real.cos ψ ≤ Real.cos (φ (i + n) - φ i) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three]) (by linarith)
  have h6 : 0 ≤ Real.sin (φ (i + n) - φ i) := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three])
  have h7 := Real.one_sub_sq_div_two_le_cos (x := ψ)
  have h8 : 0 ≤ Real.cos ψ := by nlinarith
  have h9 : pt v φ (i + n) c' - pt v φ i c = (v (i + n) - v i) + c'.1 • J (e (φ (i + n))) + c'.2 • e (φ (i + n)) - (pt v φ i c - v i) := by
    unfold pt
    abel
  have h10 : inner ℝ (J (e (φ i))) (pt v φ (i + n) c' - pt v φ i c) =
      inner ℝ (J (e (φ i))) (v (i + n) - v i) + c'.1 * Real.cos (φ (i + n) - φ i) + c'.2 * Real.sin (φ (i + n) - φ i) - c.1 := by
    rw [h9, inner_sub_right _ _ (pt v φ i c - v i), inner_J_pt, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_J_J_e, inner_J_e]
  have h11 : inner ℝ (J (e (φ i))) (pt v φ (i + n) c' - pt v φ i c) ≤ dist (pt v φ i c) (pt v φ (i + n) c') := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_Je, one_mul, dist_comm, dist_eq_norm]
  have h12 : 3 * Real.cos ψ ≤ c'.1 * Real.cos (φ (i + n) - φ i) := mul_le_mul h3 h5 h8 (by linarith)
  have h13 : (B : ℝ) * Real.cos ψ ≤ n * Real.cos ψ := mul_le_mul_of_nonneg_right hn h8
  have h14 := mul_nonneg hy h6
  have h15 : ((B : ℝ) + 3) * (1 - ψ ^ 2 / 2) ≤ (B + 3) * Real.cos ψ := mul_le_mul_of_nonneg_left h7 (by positivity)
  linarith

theorem far_sep (w : Walk X o R ε v φ) (hR : 0 < R) {ψ G : ℝ} (hbig : 1 + 2 * G ≤ R * (1 - Real.cos ψ - 2 * ε)) {i i' : ℕ}
    (hd : Real.cos (φ i' - φ i) ≤ Real.cos ψ) {c c' : ℝ × ℝ} (hc : |c.1| + |c.2| ≤ G) (hc' : |c'.1| + |c'.2| ≤ G) :
    1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  have h1 := norm_pt_sub_le v φ i c
  have h2 := norm_pt_sub_le v φ i' c'
  have h3 := w.pos i
  have h4 := w.pos i'
  have h5 : R * (1 - Real.cos (φ i' - φ i)) ≤ ‖R • e (φ i) - R • e (φ i')‖ := by
    have h := real_inner_le_norm (e (φ i)) (R • e (φ i) - R • e (φ i'))
    rw [norm_e, one_mul, inner_sub_right, inner_smul_right, inner_smul_right, inner_e_e, inner_e_e, sub_self, Real.cos_zero] at h
    have h' : Real.cos (φ i - φ i') = Real.cos (φ i' - φ i) := by rw [← Real.cos_neg]; congr 1; ring
    rw [h'] at h
    linarith
  have h6 : R • e (φ i) - R • e (φ i') = (pt v φ i c - pt v φ i' c') - (pt v φ i c - v i) + (pt v φ i' c' - v i') -
      (v i - o - R • e (φ i)) + (v i' - o - R • e (φ i')) := by abel
  have h7 : ‖R • e (φ i) - R • e (φ i')‖ ≤ ‖pt v φ i c - pt v φ i' c'‖ + ‖pt v φ i c - v i‖ + ‖pt v φ i' c' - v i'‖ +
      ‖v i - o - R • e (φ i)‖ + ‖v i' - o - R • e (φ i')‖ := by
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    exact norm_sub_le _ _
  have h8 : R * (1 - Real.cos ψ) ≤ R * (1 - Real.cos (φ i' - φ i)) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  rw [dist_eq_norm]
  linarith

theorem pt_per (w : Walk X o R ε v φ) (i : ℕ) (c : ℝ × ℝ) : pt v φ (i + X.card) c = pt v φ i c := by
  unfold pt
  rw [w.per_v, w.per_φ, e_add_two_pi]

theorem blocks_sep (w : Walk X o R ε v φ) (hR : 0 < R) {B : ℕ} {ψ G : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10)
    (hbig : 1 + 2 * G ≤ R * (1 - Real.cos ψ - 2 * ε)) {i i' : ℕ} (hi : i + B ≤ i') (hi' : i' + B ≤ i + X.card) {c c' : ℝ × ℝ}
    (hc3 : 3 ≤ c.1) (hcB : c.1 ≤ B - 3) (hcy : 0 ≤ c.2) (hc3' : 3 ≤ c'.1) (hcB' : c'.1 ≤ B - 3) (hcy' : 0 ≤ c'.2)
    (hc : |c.1| + |c.2| ≤ G) (hc' : |c'.1| + |c'.2| ≤ G) : 1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  have h0 : φ i ≤ φ i' := w.mono (by omega)
  rcases le_or_gt (φ i' - φ i) ψ with h | h
  · exact near_sep w hψ1 hψB hi h hcB hc3' hcy'
  rcases le_or_gt (φ (i + X.card) - φ i') ψ with h1 | h1
  · rw [dist_comm, ← pt_per w i c]
    exact near_sep w hψ1 hψB hi' h1 hcB' hc3 hcy
  · rw [w.per_φ] at h1
    refine far_sep w hR hbig ?_ hc hc'
    rcases le_or_gt (φ i' - φ i) Real.pi with h2 | h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hψ0 h2 h.le
    · have h3 : Real.cos (φ i' - φ i) = Real.cos (2 * Real.pi - (φ i' - φ i)) := by rw [Real.cos_two_pi_sub]
      rw [h3]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hψ0 (by linarith) (by linarith)

/-- **The new set**: the points of `A` in the hull of the cell, and the new points of all blocks. -/
theorem exists_newSet (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {A : Finset ℝ²} (hXA : X ⊆ A) (hA : Sep (A : Set ℝ²)) {B : ℕ} {Y ρ σ ψ : ℝ}
    (hσ : B * (B / R + ε) ≤ σ) (hσ1 : σ ≤ 1 / 20) (hσρ : σ ≤ ρ) (hρ : 0 < ρ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10)
    (hbig : 1 + 2 * (B + |Y|) ≤ R * (1 - Real.cos ψ - 2 * ε)) (T : Finset ℕ) (Q : ℕ → Finset (ℝ × ℝ)) (hT : ∀ t ∈ T, (t + 1) * B ≤ X.card)
    (hQ : ∀ t ∈ T, Pattern B Y ρ (Q t)) :
    ∃ A' : Finset ℝ², A'.card = (A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card + ∑ t ∈ T, (Q t).card ∧ Sep (A' : Set ℝ²) ∧
      ∀ x ∈ A', x ∈ convexHull ℝ (X : Set ℝ²) ∨ ∃ t ∈ T, ∃ c ∈ Q t, x = pt v φ (t * B) c := by
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
  have hbd : ∀ t ∈ T, ∀ c ∈ Q t, 0 ≤ c.2 ∧ |c.1| + |c.2| ≤ B + |Y| := by
    intro t ht c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := (hQ t ht).1 c hc
    have h5 : 0 ≤ c.2 := by linarith
    refine ⟨h5, ?_⟩
    rw [abs_of_nonneg h5, abs_of_nonneg (by linarith : 0 ≤ c.1)]
    linarith [le_abs_self Y]
  have hnew : ∀ t ∈ T, ∀ c ∈ Q t, ∀ t' ∈ T, ∀ c' ∈ Q t', (t ≠ t' ∨ c ≠ c') → 1 ≤ dist (pt v φ (t * B) c) (pt v φ (t' * B) c') := by
    have hlt : ∀ t ∈ T, ∀ c ∈ Q t, ∀ t' ∈ T, ∀ c' ∈ Q t', t < t' → 1 ≤ dist (pt v φ (t * B) c) (pt v φ (t' * B) c') := by
      intro t ht c hc t' ht' c' hc' h
      obtain ⟨h1, h2, -, -, -⟩ := (hQ t ht).1 c hc
      obtain ⟨h1', h2', -, -, -⟩ := (hQ t' ht').1 c' hc'
      have h3 : (t + 1) * B ≤ t' * B := Nat.mul_le_mul_right B h
      have h4 := hT t' ht'
      rw [add_mul, one_mul] at h3 h4
      exact blocks_sep w hR hψ0 hψ1 hψB hbig h3 (by omega) h1 h2 (hbd t ht c hc).1 h1' h2' (hbd t' ht' c' hc').1 (hbd t ht c hc).2 (hbd t' ht' c' hc').2
    intro t ht c hc t' ht' c' hc' h
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · exact hlt t ht c hc t' ht' c' hc' h1
    · subst h1
      have h2 : c ≠ c' := by tauto
      have h3 := (hQ t ht).2 c hc c' hc' h2
      rw [← dist_pt_pt_sq v φ (t * B) c c'] at h3
      by_contra h4
      have h5 := dist_nonneg (x := pt v φ (t * B) c) (y := pt v φ (t * B) c')
      nlinarith [not_le.1 h4]
    · rw [dist_comm]
      exact hlt t' ht' c' hc' t ht c hc h1
  have hold : ∀ t ∈ T, ∀ c ∈ Q t, ∀ z ∈ A, z ∈ convexHull ℝ (X : Set ℝ²) → 1 ≤ dist (pt v φ (t * B) c) z := by
    intro t ht c hc z hz hzX
    obtain ⟨h1, h2, h3, -, h5⟩ := (hQ t ht).1 c hc
    have h6 : B ≤ X.card := le_trans (by nlinarith) (hT t ht)
    exact kept_sep w hR hε hXA hA h6 hσ hσ1 hσρ hρ (t * B) hz hzX h1 h2 h3 h5
  refine ⟨A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²)) ∪ T.biUnion (fun t => (Q t).image (pt v φ (t * B))), ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
    · congr 1
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.card_image_of_injOn
      intro c hc c' hc' h
      by_contra hne
      have := hnew t ht c hc t ht c' hc' (Or.inr hne)
      rw [h, dist_self] at this
      linarith
    · intro t ht t' ht' hne
      show Disjoint ((Q t).image (pt v φ (t * B))) ((Q t').image (pt v φ (t' * B)))
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc', h⟩ := Finset.mem_image.1 hx'
      have := hnew t ht c hc t' ht' c' hc' (Or.inl hne)
      rw [h, dist_self] at this
      linarith
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, hx'⟩ := Finset.mem_biUnion.1 hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx'
      have := hold t ht c hc _ (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      rw [dist_self] at this
      linarith
  · intro x hx y hy hne
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx <;> rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · exact hA x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
    · obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      rw [dist_comm]
      exact hold t ht c hc x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact hold t ht c hc y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨t', ht', hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy
      apply hnew t ht c hc t' ht' c' hc'
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      exact hne (by rw [not_not.1 h1, not_not.1 h2])
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl (Finset.mem_filter.1 hx).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact Or.inr ⟨t, ht, c, hc, rfl⟩

end

end E99Hoop.Corner.Glue
