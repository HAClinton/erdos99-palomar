module

public import E99Hoop.ShortRun.LongStrip

@[expose] public section

/-!
# Case (T) of 6.7, part 6: one pair of scales (Lean push HRIM)

A run `(a, N)` is cut into `K` runs of `2^q n` sides, each of these into `2^q` leaves of `n` sides (and a small rest).
* `Lg.good_leaf`: a leaf below clean runs only, whose run of level `q` is not turned by `M/S` or more against the lattice of `(a, N)`, is in the class;
* `Lg.count_leaves`: every leaf is good, or below an unclean run, or below a turned run;
* `Lg.final_arith`: the sum. The good leaves pay `g` a side, a turned run pays about `b` a side at the rim ((T1)) and about `b` a side below ((T2)), together `1.96 b > √3 b`; if few
  runs are turned, the excess `> ϑA N` of case 4 pays for the rest;
* `Lg.one_scale`: so the run is not bad if the leaves below unclean runs are few.

Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Lg

open Rim Price

noncomputable section

variable {A : Finset ℝ²}

theorem final_arith {b g ϑA N nG B w Q T sh cG cW E C : ℝ} (hb : 0 < b) (hg0 : 0 ≤ g) (hg : g ≤ 17321 / 10000 * b) (hu : 0 < ϑA * N) (hw : 0 ≤ w) (hB0 : 0 ≤ B)
    (hQ0 : 0 ≤ Q) (hN : N ≤ nG + B + w + Q) (hB : b * B ≤ ϑA * N / 160) (hQ : b * Q ≤ ϑA * N / 160) (hT : b * T ≤ ϑA * N / 160) (h1 : g * nG - sh ≤ cG)
    (h2 : 98 / 100 * b * w ≤ cW) (h3 : ϑA * N < E) (h4 : 98 / 100 * b * w - 296 / 100 * (b * T) ≤ E) (h5 : cG + cW + E ≤ C) : g * N - sh < C := by
  have k1 := mul_le_mul_of_nonneg_left hN hg0
  have k2 := mul_le_mul_of_nonneg_right hg (add_nonneg hB0 hQ0)
  have k3 := mul_le_mul_of_nonneg_right hg hw
  have k4 : 0 ≤ b * w := mul_nonneg hb.le hw
  rcases le_total (b * w) (ϑA * N / 4) with h | h
  · linarith
  · linarith

theorem count_leaves (K q : ℕ) (W G B : Finset ℕ) (h : ∀ j < K * 2 ^ q, j / 2 ^ q ∈ W ∨ j ∈ G ∨ j ∈ B) : K * 2 ^ q ≤ G.card + B.card + 2 ^ q * W.card := by
  classical
  have hpos : 0 < 2 ^ q := by positivity
  set R := (Finset.range (K * 2 ^ q)).filter fun j => j / 2 ^ q ∈ W with hR
  have h1 : R.card ≤ 2 ^ q * W.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => j / 2 ^ q) (fun j hj => (Finset.mem_filter.1 hj).2) _ fun k _ => ?_
    have h2 : R.filter (fun j => j / 2 ^ q = k) ⊆ Finset.Ico (k * 2 ^ q) (k * 2 ^ q + 2 ^ q) := by
      intro j hj
      have h3 := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_Ico]
      have h4 := Nat.div_add_mod j (2 ^ q)
      have h5 := Nat.mod_lt j hpos
      have h6 := Nat.zero_le (j % 2 ^ q)
      rw [h3, mul_comm] at h4
      constructor <;> linarith
    refine (Finset.card_le_card h2).trans ?_
    rw [Nat.card_Ico]
    omega
  have h2 : Finset.range (K * 2 ^ q) ⊆ (G ∪ B) ∪ R := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_union]
    rcases h j (Finset.mem_range.1 hj) with h3 | h3
    · exact Or.inr (Finset.mem_filter.2 ⟨hj, h3⟩)
    · exact Or.inl h3
  have h3 := (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le G B) h1))
  rwa [Finset.card_range] at h3

/-- The run `k` of level `l` is clean, in the wide sense. -/
def NodeClean (H : RimData A) (ι ϑ₂ : ℝ) (a : ℤ) (n l k : ℕ) : Prop :=
  exIn H.tri (H.band (node a n l k) (2 ^ l * n) (ι * (2 ^ l * n : ℕ) / 64) (6 * (ι * (2 ^ l * n : ℕ)))) ≤ ϑ₂ * (2 ^ l * n : ℕ)

theorem good_leaf {H : RimData A} {ι σ ϑ ϑ₂ η θr θ N₀ M : ℝ} (hι : 0 < ι) (hσ : 0 < σ) (hη : 0 < η) (hU : Unique ι σ η N₀) (hϑ₂ : ϑ₂ ≤ ϑ) {a : ℤ} {n q N : ℕ} (hn : 1 ≤ n)
    (hN₀ : N₀ ≤ n) (hD : (2 ^ q * n : ℝ) ≤ H.D / 1000) (hN : 2 * n ≤ N) (hM : M ≤ η * 2 ^ q) {Λ : ℕ → ℕ → ℝ} {p : ℕ → ℕ → ℝ²} {j : ℕ}
    (hΛ : ∀ l ≤ q, WideFit H ι σ (node a n l (j / 2 ^ l)) (2 ^ l * n) (Λ l (j / 2 ^ l)) (p l (j / 2 ^ l))) (hcl : NodeClean H ι ϑ₂ a n 0 j)
    (hθ : tiltDist θ θr ≤ 4 * η / N) (hj : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M) : Right H ι σ ϑ η θr (node a n 0 j) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hιn : 0 < ι * n := by positivity
  have hNR : 2 * (n : ℝ) ≤ N := by exact_mod_cast hN
  have e0 : 2 ^ 0 * n = n := by rw [pow_zero, one_mul]
  have ej : j / 2 ^ 0 = j := by rw [pow_zero, Nat.div_one]
  refine ⟨?_, Λ 0 j, p 0 j, ?_, ?_⟩
  · unfold NodeClean at hcl
    rw [e0] at hcl
    refine (exIn_mono H (band_sub H le_rfl le_rfl ?_ ?_)).trans (hcl.trans (mul_le_mul_of_nonneg_right hϑ₂ hn0.le))
    · linarith
    · linarith
  · have h1 := hΛ 0 (Nat.zero_le _)
    rw [e0, ej] at h1
    exact h1.strip hι hσ
  · have h1 := chain hι hσ hη hU hn hN₀ hD hΛ
    rw [ej] at h1
    have h2 : tiltDist (Λ q (j / 2 ^ q)) θ ≤ η / n := by
      rw [le_div_iff₀ hn0]
      push_cast at hj
      have h3 : (2 : ℝ) ^ q * (tiltDist (Λ q (j / 2 ^ q)) θ * n) ≤ 2 ^ q * η := by linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h3 := tiltDist_triangle (Λ 0 j) (Λ q (j / 2 ^ q)) θr
    have h4 := tiltDist_triangle (Λ q (j / 2 ^ q)) θ θr
    rw [tiltDist_comm (Λ 0 j) (Λ q (j / 2 ^ q))] at h3
    have h5 : 4 * η / N ≤ 2 * (η / n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hn0]
      nlinarith
    have h6 : 4 * η / (n : ℝ) = 4 * (η / n) := by ring
    rw [h6]
    linarith

set_option maxHeartbeats 1600000 in
theorem one_scale {b ι σ η ϑ ϑ₂ N₀ ϑA σ₀ NL ΛR ρR DR : ℝ} (hb : 0 < b) (hι : 0 < ι) (hι1 : ι ≤ 1 / 200) (hσ : 0 < σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ 1 / 200) (hη : 0 < η)
    (hϑ : ϑ ≤ ι * b / 8) (hϑ₂0 : 0 < ϑ₂) (hϑ₂ϑ : ϑ₂ ≤ ϑ) (hϑ₂ : ϑ₂ ≤ ι * b / 40) (hSt : StripAt b σ₀) (hFW : FlatWindow) (hU : Unique ι σ η N₀)
    (hLat : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), NL ≤ N → (N : ℝ) ≤ H.D / 1000 → exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N →
      ∃ (θ : ℝ) (p : ℝ²), WideFit H ι σ a N θ p)
    (hρR : 0 < ρR) (hRim : ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), DR ≤ H.D → ΛR * √H.D ≤ N → (N : ℝ) ≤ ρR * H.D →
      exIn H.tri (H.band a N (ι * N / 64) (6 * (ι * N))) ≤ ϑ₂ * N → 98 / 100 * b * N ≤ exIn H.tri (H.band a N 0 (ι * N / 2)))
    (hϑA : 0 < ϑA) (K : ℕ) (hK : 8 ≤ K) (hKϑ : 160 * b / ϑA ≤ K) :
    ∃ q : ℕ, ∃ X Λ : ℝ, ∃ ρ > 0, ∀ (A : Finset ℝ²) (H : RimData A) (g θr : ℝ) (V : Finset ℤ) (a : ℤ) (N : ℕ), DR ≤ H.D → X ≤ N → Λ * √H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
      0 ≤ g → g ≤ √3 * b → Right H ι σ ϑ η θr a N → Shorter H ι σ ϑ η θr g N₀ V a N → ϑA * N < exIn H.tri (H.band a N (ι * N / 6) (3 * ι * N)) →
      ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * (N / (K * 2 ^ q) : ℕ)) l) ≤ ϑ₂ * (ϑA / (160 * b)) * N → NotBad H ι g V a N := by
  classical
  have hK0 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  obtain ⟨M, XS, hS⟩ := strip_use hb hSt hι hι1 hσ hσ1 hσ2 hϑ hϑ₂ K hK
  obtain ⟨ρF, hρF, NF, hF⟩ := hFW (ι / (25 * K)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  obtain ⟨q₀, hq₀⟩ := pow_unbounded_of_one_lt (M / η) (one_lt_two (α := ℝ))
  set q := q₀ + 3 with hq
  have h2q : (8 : ℝ) ≤ 2 ^ q := by
    have : (1 : ℝ) ≤ 2 ^ q₀ := one_le_pow₀ (by norm_num)
    rw [hq, pow_add]
    linarith
  have hMq : M ≤ η * 2 ^ q := by
    have h1 := (div_lt_iff₀ hη).1 hq₀
    have h2 : (2 : ℝ) ^ q₀ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  set Q : ℝ := K * 2 ^ q with hQ
  have hQ0 : 0 < Q := by positivity
  set X : ℝ := Q * (|N₀| + |NL| + |XS| + 102) + 160 * b * Q / ϑA + |NF| with hX
  refine ⟨q, X, 2 * K * |ΛR|, min (min (1 / 1000) ρR) ρF, lt_min (lt_min (by norm_num) hρR) hρF, fun A H g θr V a N hDR hN hΛN hρN hg0 hg hR hsh hex hlev => ?_⟩
  have hD := H.D_ge
  have hD0 : 0 < H.D := by linarith
  have hN1 : (N : ℝ) ≤ H.D / 1000 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left (1 / 1000 : ℝ) ρR) : min (min (1 / 1000) ρR) ρF ≤ 1 / 1000) hD0.le
    linarith
  have hN2 : (N : ℝ) ≤ ρR * H.D := hρN.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hD0.le)
  have hN3 : (N : ℝ) ≤ ρF * H.D := hρN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
  -- the size of a leaf
  set n := N / (K * 2 ^ q) with hn
  have hKq : 0 < K * 2 ^ q := by positivity
  have hnN : K * 2 ^ q * n ≤ N := Nat.mul_div_le N _
  have hNn : N < K * 2 ^ q * n + K * 2 ^ q := by
    have h1 := Nat.div_add_mod N (K * 2 ^ q)
    have h2 := Nat.mod_lt N hKq
    rw [← hn] at h1
    omega
  have hnN' : Q * n ≤ N := by
    have : ((K * 2 ^ q * n : ℕ) : ℝ) ≤ N := Nat.cast_le.2 hnN
    push_cast at this
    exact this
  have hNn' : (N : ℝ) < Q * n + Q := by
    have : (N : ℝ) < ((K * 2 ^ q * n + K * 2 ^ q : ℕ) : ℝ) := Nat.cast_lt.2 hNn
    push_cast at this
    exact this
  have hx1 : 0 ≤ 160 * b * Q / ϑA := by positivity
  have hx2 : 0 ≤ Q * (|N₀| + |NL| + |XS|) := by positivity
  have hnX : |N₀| + |NL| + |XS| + 101 < n := by
    have h1 : Q * (|N₀| + |NL| + |XS| + 102) < Q * (n + 1) := by
      have := abs_nonneg NF
      linarith
    have := lt_of_mul_lt_mul_left h1 hQ0.le
    linarith
  have a1 := abs_nonneg N₀
  have a2 := abs_nonneg NL
  have a3 := abs_nonneg XS
  have hnN₀ : N₀ ≤ n := by linarith [le_abs_self N₀]
  have hnNL : NL ≤ n := by linarith [le_abs_self NL]
  have hnXS : XS ≤ n := by linarith [le_abs_self XS]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := Nat.cast_pos.1 hn0
  have hN0 : (0 : ℝ) < N := by
    have : 0 < Q * n := by positivity
    linarith
  -- the runs of level q
  set S := 2 ^ q * n with hSdef
  have hSc : (S : ℝ) = 2 ^ q * n := by rw [hSdef]; push_cast; ring
  have hKS : K * S ≤ N := by rw [hSdef, ← mul_assoc]; exact hnN
  have hQS : Q * n = K * S := by rw [hSc, hQ]; ring
  have hnS : (n : ℝ) ≤ S := by rw [hSc]; nlinarith
  have hS0 : (0 : ℝ) < S := hn0.trans_le hnS
  have hS1 : 1 ≤ S := Nat.cast_pos.1 hS0
  have hNKS : (N : ℝ) ≤ 103 / 100 * (K * S) := by
    rw [← hQS]
    have h1 : Q * 101 ≤ Q * n := mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    linarith
  have hKS' : (K : ℝ) * S ≤ N := hQS ▸ hnN'
  have hSN : (S : ℝ) ≤ N := by nlinarith
  have hbQ : b * Q ≤ ϑA * N / 160 := by
    have h1 : 160 * b * Q / ϑA ≤ N := by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [abs_nonneg NF]
    rw [div_le_iff₀ hϑA] at h1
    linarith
  have hbS : b * S ≤ ϑA * N / 160 := by
    rw [div_le_iff₀ hϑA] at hKϑ
    have h1 := mul_le_mul_of_nonneg_right hKϑ hS0.le
    have h2 := mul_le_mul_of_nonneg_left hKS' hϑA.le
    linarith
  have hlev_le : ∀ l ≤ q, ((2 ^ l * n : ℕ) : ℝ) ≤ S := by
    intro l hl
    exact Nat.cast_le.2 (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by norm_num) hl))
  have hlev_ge : ∀ l : ℕ, (n : ℝ) ≤ ((2 ^ l * n : ℕ) : ℝ) := by
    intro l
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_left n (by positivity))
  -- the lattices of the clean runs
  have hex_lat : ∀ l k : ℕ, ∃ (θ : ℝ) (p : ℝ²), l ≤ q → NodeClean H ι ϑ₂ a n l k → WideFit H ι σ (node a n l k) (2 ^ l * n) θ p := by
    intro l k
    by_cases h : l ≤ q ∧ NodeClean H ι ϑ₂ a n l k
    · obtain ⟨θ, p, h1⟩ := hLat A H (node a n l k) (2 ^ l * n) (hnNL.trans (hlev_ge l)) (((hlev_le l h.1).trans hSN).trans hN1) h.2
      exact ⟨θ, p, fun _ _ => h1⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ p hΛ using hex_lat
  obtain ⟨θ, pθ, hθ, hθr⟩ := hR.lat
  -- the leaves below unclean runs
  obtain ⟨B, hBmem, hBcard⟩ : ∃ B : Finset ℕ, (∀ j < K * 2 ^ q, (∃ l ≤ q, ¬ NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) → j ∈ B) ∧
      ϑ₂ * (n * B.card) ≤ ∑ l ∈ Finset.range (q + 1), exIn H.tri (lev H a N (ι * n) l) := by
    refine ⟨_, fun j hj h => Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩, bad_le H a N K q n hnN (by linarith) (NodeClean H ι ϑ₂ a n) (fun l k _ _ h => ?_) hϑ₂0⟩
    have h1 := (not_le.1 h).le
    have e1 : ι * ((2 ^ l * n : ℕ) : ℝ) = ι * n * 2 ^ l := by push_cast; ring
    rw [e1] at h1
    push_cast at h1
    exact h1
  have hBN : b * (n * B.card) ≤ ϑA * N / 160 := by
    have h1 := hBcard.trans hlev
    rw [mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h1 hϑ₂0) hb.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  -- the turned runs and the good leaves
  set W := (Finset.range K).filter fun k => NodeClean H ι ϑ₂ a n q k ∧ M ≤ S * tiltDist (Λ q k) θ with hW
  set G := (Finset.range (K * 2 ^ q)).filter fun j => (∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)) ∧ j / 2 ^ q ∉ W with hG
  have hWK : ∀ k ∈ W, k < K := fun k hk => Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  have hcount := count_leaves K q W G B fun j hj => by
    by_cases h1 : j / 2 ^ q ∈ W
    · exact Or.inl h1
    · by_cases h2 : ∀ l ≤ q, NodeClean H ι ϑ₂ a n l (j / 2 ^ l)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h2, h1⟩))
      · push Not at h2
        exact Or.inr (Or.inr (hBmem j hj h2))
  have hcount' : Q ≤ G.card + B.card + 2 ^ q * W.card := by
    have : ((K * 2 ^ q : ℕ) : ℝ) ≤ ((G.card + B.card + 2 ^ q * W.card : ℕ) : ℝ) := Nat.cast_le.2 hcount
    push_cast at this
    exact this
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ K * 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      nlinarith
    exact (Nat.mul_le_mul_right n h1).trans hnN
  have hleafend : ∀ j ∈ G, j * n + n ≤ N := fun j hj => by
    have h1 := Nat.mul_le_mul_right n (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
    rw [Nat.succ_mul] at h1
    omega
  have hnode0 : ∀ j, node a n 0 j = a + ((j * n : ℕ) : ℤ) := fun j => by rw [node, pow_zero, one_mul]
  have hgood : ∀ j ∈ G, g * n - share V (node a n 0 j) n ≤ H.cost ι (node a n 0 j) n := by
    intro j hj
    obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
    have hjK : j / 2 ^ q < K := (Nat.div_lt_iff_lt_mul (by positivity)).2 (Finset.mem_range.1 hj1)
    have hj4 : ((2 ^ q * n : ℕ) : ℝ) * tiltDist (Λ q (j / 2 ^ q)) θ < M := by
      by_contra hcon
      exact hj3 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjK, hj2 q le_rfl, not_lt.1 hcon⟩)
    have hc0 := hj2 0 (Nat.zero_le _)
    rw [pow_zero, Nat.div_one] at hc0
    have hr := good_leaf hι hσ hη hU hϑ₂ϑ hn1 hnN₀ (by rw [← hSc]; exact hSN.trans hN1) h2n hMq (fun l hl => hΛ l _ hl (hj2 l hl)) hc0 hθr hj4
    have h1 := hleafend j hj
    exact (hsh (node a n 0 j) n (by rw [hnode0]; omega) (by rw [hnode0]; omega) (by omega) hnN₀ hr).le
  have hshare : ∑ j ∈ G, share V (node a n 0 j) n ≤ share V a N := by
    refine sum_share_le V G (fun j => node a n 0 j) (fun _ => n) a N (fun j hj => ?_) fun i hi j hj hij => ?_
    · have h1 := hleafend j hj
      simp only [hnode0]
      constructor <;> omega
    · simp only [hnode0]
      rcases lt_or_gt_of_ne hij with h | h
      · left
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
      · right
        have h1 := Nat.mul_le_mul_right n h
        rw [Nat.succ_mul] at h1
        omega
  have hsumG : g * (n * G.card) - share V a N ≤ ∑ j ∈ G, H.cost ι (node a n 0 j) n := by
    have h1 := Finset.sum_le_sum hgood
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hrimΛ : ΛR * √H.D ≤ S := by
    have h1 : ΛR * √H.D ≤ |ΛR| * √H.D := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
    have h2 : K * (2 * (|ΛR| * √H.D)) ≤ K * (103 / 100 * S) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hKpos
    linarith
  have hsumW : 98 / 100 * b * (S * W.card) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) := by
    have h1 : ∑ _k ∈ W, 98 / 100 * b * (S : ℝ) ≤ ∑ k ∈ W, exIn H.tri (H.band (node a n q k) S 0 (ι * S / 2)) :=
      Finset.sum_le_sum fun k hk => hRim A H (node a n q k) S hDR hrimΛ (hSN.trans hN2) (Finset.mem_filter.1 hk).2.1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  -- below
  have hdeep := hS A H a N S θ pθ W (Λ q) (p q) (hnXS.trans hnS) hS1 hKS hNKS
    (hF A H a N (by
      have : 0 ≤ Q * (|N₀| + |NL| + |XS| + 102) := by positivity
      linarith [le_abs_self NF]) hN3) hθ hR.clean fun k hk => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
        exact ⟨Finset.mem_range.1 h1, hΛ q k le_rfl h2, h2, h3⟩
  have hιS : 0 < ι * S := by positivity
  have hιSN : 8 * (ι * S) ≤ ι * N := by
    have h1 : 8 * (S : ℝ) ≤ N := (mul_le_mul_of_nonneg_right hK0 hS0.le).trans hKS'
    have := mul_le_mul_of_nonneg_left h1 hι.le
    linarith
  have hE : ϑA * N < exIn H.tri (H.band a N (6 / 10 * (ι * S)) (3 * ι * N)) :=
    hex.trans_le (exIn_mono H (band_sub H le_rfl le_rfl (by linarith) le_rfl))
  have hsplit := cost_split H (X := ι * S / 2) (Y := 6 / 10 * (ι * S)) (a := a) (N := N) (K := K) (q := q) (n := n) hι (by linarith) hnN W G hWK
    (fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2.2⟩)
    (by
      have h1 : 8 * (n : ℝ) ≤ S := by rw [hSc]; exact mul_le_mul_of_nonneg_right h2q hn0.le
      have := mul_le_mul_of_nonneg_left h1 hι.le
      linarith) le_rfl (by linarith) (by linarith)
  have h3b : g ≤ 17321 / 10000 * b := by
    have h1 : √3 ≤ 17321 / 10000 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact hg.trans (mul_le_mul_of_nonneg_right h1 hb.le)
  refine final_arith (nG := n * G.card) (B := n * B.card) (w := S * W.card) (Q := Q) (T := S) hb hg0 h3b (by positivity) (by positivity) (by positivity) hQ0.le ?_ hBN hbQ hbS
    hsumG hsumW hE ?_ hsplit
  · have h1 := mul_le_mul_of_nonneg_left hcount' hn0.le
    have h2 : (n : ℝ) * (G.card + B.card + 2 ^ q * W.card) = n * G.card + n * B.card + S * W.card := by rw [hSc]; ring
    linarith
  · refine le_trans (le_of_eq ?_) hdeep
    ring

end

end Lg

end ShortRun

end E99Hoop
