module

public import E99Hoop.LargeCell.Seq

@[expose] public section

/-!
# E99Hoop, Section 1: the ultrafilter, negligible quantities, sizes, reversal of strips (Lean push HLARGE)
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

theorem U_le : U ≤ atTop := Nat.hyperfilter_le_atTop

instance U_neBot : NeBot U := (hyperfilter ℕ).neBot

theorem eventually_U {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p k) : ∀ᶠ k in U, p k := h.filter_mono U_le

theorem not_eventually_U {p : ℕ → Prop} : (¬ ∀ᶠ k in U, p k) ↔ ∀ᶠ k in U, ¬ p k :=
  (Ultrafilter.eventually_not (f := hyperfilter ℕ) (p := p)).symm

theorem eventually_or_U {p q : ℕ → Prop} : (∀ᶠ k in U, p k ∨ q k) ↔ (∀ᶠ k in U, p k) ∨ ∀ᶠ k in U, q k :=
  Ultrafilter.eventually_or (f := hyperfilter ℕ)

/-- A finite choice is constant along `U`. -/
theorem eventually_exists_mem_U {α : Type*} (s : Finset α) {p : ℕ → α → Prop} (h : ∀ᶠ k in U, ∃ a ∈ s, p k a) :
    ∃ a ∈ s, ∀ᶠ k in U, p k a := by
  by_contra hno
  push Not at hno
  have h1 : ∀ a ∈ s, ∀ᶠ k in U, ¬ p k a := fun a ha => not_eventually_U.1 (by simpa using hno a ha)
  have h2 := (Filter.eventually_all_finset s).2 h1
  obtain ⟨k, ⟨a, ha, hk⟩, hk'⟩ := (h.and h2).exists
  exact hk' a ha hk

/-- A sequence in a compact set converges along `U`. -/
theorem exists_lim_U {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K) {f : ℕ → α} (h : ∀ᶠ k in U, f k ∈ K) :
    ∃ a ∈ K, Tendsto f U (nhds a) := by
  obtain ⟨a, ha, hle⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (le_principal_iff.2 h)
  exact ⟨a, ha, hle⟩

variable (S : LexSeq)

namespace LexSeq

/- ### Size -/

theorem R_pos (k : ℕ) : 0 < S.R k := by
  have hc : (S.A k).card = S.n k := (S.lex k).isMinimalOptimum.isOptimal.1
  have h3 := S.three k
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (S.A k).card by omega)
  have h1 := lex_sep (S.lex k) a ha b hb hab
  have h2 := Metric.dist_le_diam_of_mem (S.A k).finite_toSet.isBounded (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
  unfold R D
  linarith

theorem D_eq (k : ℕ) : S.D k = 2 * S.R k := by
  unfold R
  ring

theorem R_ge (M : ℝ) : ∀ᶠ k in U, M ≤ S.R k := by
  obtain ⟨N, hN⟩ := exists_diam_ge (2 * M)
  refine eventually_U ?_
  filter_upwards [S.tend.eventually_ge_atTop N] with k hk
  have := hN _ hk _ (S.lex k).isMinimalOptimum.isOptimal
  unfold R D
  linarith

/- ### Negligible -/

variable {S}

theorem Negl.mono {f g : ℕ → ℝ} (h : S.Negl g) (hfg : ∀ᶠ k in U, f k ≤ g k) : S.Negl f := by
  intro ε hε
  filter_upwards [h ε hε, hfg] with k h1 h2 using h2.trans h1

theorem Negl.add {f g : ℕ → ℝ} (h : S.Negl f) (h' : S.Negl g) : S.Negl (fun k => f k + g k) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with k h1 h2
  linarith

theorem Negl.const_mul {f : ℕ → ℝ} (h : S.Negl f) {c : ℝ} (hc : 0 ≤ c) : S.Negl (fun k => c * f k) := by
  intro ε hε
  have hc1 : 0 < c + 1 := by linarith
  filter_upwards [h (ε / (c + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc c * f k ≤ c * (ε / (c + 1) * S.R k) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (c + 1) * (ε / (c + 1) * S.R k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * S.R k := by field_simp

theorem negl_const (c : ℝ) : S.Negl (fun _ => c) := by
  intro ε hε
  filter_upwards [S.R_ge (c / ε)] with k hk
  rw [div_le_iff₀ hε] at hk
  linarith

theorem Negl.tendsto {f : ℕ → ℝ} (h : S.Negl (fun k => |f k|)) : Tendsto (fun k => (S.R k)⁻¹ * f k) U (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with k hk
  have hR := S.R_pos k
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR]
  nlinarith

theorem Negl2.mono {f g : ℕ → ℝ} (h : S.Negl2 g) (hfg : ∀ᶠ k in U, f k ≤ g k) : S.Negl2 f := by
  intro ε hε
  filter_upwards [h ε hε, hfg] with k h1 h2 using h2.trans h1

theorem Negl2.add {f g : ℕ → ℝ} (h : S.Negl2 f) (h' : S.Negl2 g) : S.Negl2 (fun k => f k + g k) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with k h1 h2
  linarith

theorem Negl2.const_mul {f : ℕ → ℝ} (h : S.Negl2 f) {c : ℝ} (hc : 0 ≤ c) : S.Negl2 (fun k => c * f k) := by
  intro ε hε
  have hc1 : 0 < c + 1 := by linarith
  filter_upwards [h (ε / (c + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc c * f k ≤ c * (ε / (c + 1) * S.R k ^ 2) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ (c + 1) * (ε / (c + 1) * S.R k ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε * S.R k ^ 2 := by field_simp

theorem negl2_of_linear {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ k in U, f k ≤ C * S.R k) : S.Negl2 f := by
  intro ε hε
  filter_upwards [h, S.R_ge (C / ε)] with k h1 hk
  have hR := S.R_pos k
  rw [div_le_iff₀ hε] at hk
  nlinarith

theorem Negl.mul_linear {f : ℕ → ℝ} (h : S.Negl f) {C : ℝ} (hC : 0 ≤ C) : S.Negl2 (fun k => f k * (C * S.R k)) := by
  intro ε hε
  have hc1 : 0 < C + 1 := by linarith
  filter_upwards [h (ε / (C + 1)) (by positivity)] with k h1
  have hR := S.R_pos k
  calc f k * (C * S.R k) ≤ ε / (C + 1) * S.R k * (C * S.R k) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ε / (C + 1) * S.R k * ((C + 1) * S.R k) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ε * S.R k ^ 2 := by field_simp

variable (S)

/- ### The core, reversal -/

theorem sep (k : ℕ) : Erdos99.IsSeparated (core (S.A k)) := lex_sepCore (S.lex k)
theorem tri (k : ℕ) : ¬ Erdos99.HasUnitTriangle (core (S.A k)) := lex_triCore (S.lex k)
theorem mem_st {k : ℕ} {p : ℝ² × ℝ²} : p ∈ S.st k ↔ IsStrip (core (S.A k)) p := mem_strips

theorem norm_edir {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : ‖edir p‖ = 1 := (S.mem_st.1 hp).norm_dir (S.sep k) (S.tri k)

theorem edir_fin (k : ℕ) (p : ℝ² × ℝ²) : edir (S.fin k p) = edir p := edir_hopEnd _ p

theorem rv_mem {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : S.rv k p ∈ S.st k := S.mem_st.2 (S.mem_st.1 hp).rev

theorem fin_rv {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : S.fin k (S.rv k p) = revDart p :=
  (S.mem_st.1 hp).hopEnd_rev (S.sep k) (S.tri k)

theorem rv_rv {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : S.rv k (S.rv k p) = p := by
  show revDart (S.fin k (S.rv k p)) = p
  rw [S.fin_rv hp]
  rfl

theorem edir_rv (k : ℕ) (p : ℝ² × ℝ²) : edir (S.rv k p) = -edir p := by
  unfold rv
  rw [revDart_edir, S.edir_fin]

theorem pl_rv (k : ℕ) (p : ℝ² × ℝ²) : S.pl k (S.rv k p) = S.pl k (S.fin k p) := place_revDart _ _ _

theorem pl_fin_rv {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : S.pl k (S.fin k (S.rv k p)) = S.pl k p := by
  rw [S.fin_rv hp]
  exact place_revDart _ _ _

theorem len_rv {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : S.len k (S.rv k p) = S.len k p :=
  (S.mem_st.1 hp).hopLen_rev (S.sep k) (S.tri k)

theorem norm_pl_sub_le {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : ‖S.pl k p - S.pl k (S.fin k p)‖ ≤ S.len k p / S.R k :=
  norm_place_sub_le (S.lex k) (S.R_pos k) (S.mem_st.1 hp)

theorem len_le {k : ℕ} {p : ℝ² × ℝ²} (hp : p ∈ S.st k) : (S.len k p : ℝ) ≤ 3 * S.R k := by
  have h1 := (S.mem_st.1 hp).hopLen_mul_lt (S.sep k) (S.tri k)
  have h2 : Erdos99.diam (core (S.A k)) ≤ S.D k :=
    Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (S.A k).finite_toSet.isBounded
  have h3 : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h4 : (0 : ℝ) ≤ S.len k p := Nat.cast_nonneg _
  have h5 : (S.len k p : ℝ) * (√3 / 2) < Erdos99.diam (core (S.A k)) := h1
  rw [S.D_eq] at h2
  nlinarith

/- ### Totals -/

theorem card_edgesT_le (k : ℕ) : ((edgesT (S.A k)).card : ℝ) ≤ 7 * S.R k := by
  have h1 : ((edgesT (S.A k)).card : ℝ) ≤ Real.pi * S.D k := (S.lex k).card_edgesT_le_pi_mul_diam
  have h2 := Real.pi_lt_d2
  have h3 := S.R_pos k
  rw [S.D_eq] at h1
  nlinarith

theorem card_st_le (k : ℕ) : ((S.st k).card : ℝ) ≤ 42 * S.R k := by
  have h1 : ((S.st k).card : ℝ) ≤ 6 * (edgesT (S.A k)).card := by exact_mod_cast card_strips_le (S.lex k) (S.three k)
  linarith [S.card_edgesT_le k]

theorem card_exS_filter (k : ℕ) (P : ℝ² × ℝ² → Prop) :
    (((S.exS k).filter (fun x => P x.2)).card : ℝ) = ∑ X ∈ excCells (S.A k), (((ccwSides X).filter P).card : ℝ) := by
  unfold exS
  rw [Finset.card_filter, Finset.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.card_filter]
  push_cast
  rfl

theorem card_exS_eq (k : ℕ) : ((S.exS k).card : ℝ) = ∑ X ∈ excCells (S.A k), (X.card : ℝ) := by
  unfold exS
  rw [Finset.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun X hX => ?_
  have hc := isCell_of_exc hX
  rw [card_ccwSides hc.2.1 hc.three_le]

theorem card_exS_le (k : ℕ) : ((S.exS k).card : ℝ) ≤ 35 * S.R k := by
  rw [S.card_exS_eq]
  have h1 : (∑ X ∈ excCells (S.A k), (X.card : ℝ)) ≤ 5 * (edgesT (S.A k)).card := by
    exact_mod_cast sum_card_excCells_le (S.lex k) (S.three k)
  linarith [S.card_edgesT_le k]

theorem card_flat_le (k : ℕ) {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core (S.A k))).filter (IsFlat η)).card : ℝ) ≤ 80 / η * S.R k := by
  have h1 : (((Erdos99.rhombi (core (S.A k))).filter (IsFlat η)).card : ℝ) ≤ 40 / η * S.D k :=
    card_flat_rhombi_le (S.lex k) (S.three k) hη
  rw [S.D_eq] at h1
  calc _ ≤ _ := h1
    _ = 80 / η * S.R k := by ring

end LexSeq

end E99Hoop.LargeC
