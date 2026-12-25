module

public import E99Hoop.Zigzag.Defs
public import E99Hoop.Zigzag.Lower
public import E99Hoop.Interfaces.WallFacts

@[expose] public section

/-!
# The price `φ`: first facts and the bounds (6.4) (Lean push HZIG, helper C)

* `Win.mono`, `Supplied.mono`; `supplied_price`: the infimum is supplied; `floor_of_lt`: (6.5); `price_lsc`: `φ` is lower semicontinuous.
* `tilt_pos`: a tilt that is no coincidence angle is at a positive distance from 0 modulo 60°.
* `CheapWindow`: the statement that cheap windows exist (helper B's `cheapWindow` gives it; only `h ≤ 1` is used here).
* **`priceBounds_of : 0 < b → WindowLower b → CheapWindow → PriceBounds b`**: `b/2 ≤ φ ≤ C`, and `φ(ν)` is supplied.

The turn by 60° is in `SupplyTurn.lean`.
-/

open scoped EuclideanGeometry
open Real Filter

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Rd

/- ### Windows and supplied costs -/

variable {S : Para} {ν : ℝ²}

theorem Win.mono {n : ℕ} {α c c' : ℝ} (h : S.Win n α c) (hc : c ≤ c') : S.Win n α c' := by
  obtain ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hc (by linarith))⟩

theorem Supplied.mono {c c' : ℝ} (h : S.Supplied ν c) (hc : c ≤ c') : S.Supplied ν c' := by
  intro ε hε
  filter_upwards [h ε hε] with n ⟨α, h1, h2⟩
  exact ⟨α, h1, Win.mono h2 (by linarith)⟩

/-- **The infimum is supplied**, if anything is. -/
theorem supplied_price (hne : ∃ c, S.Supplied ν c) : S.Supplied ν (S.price ν) := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := exists_lt_of_csInf_lt (s := {c | S.Supplied ν c}) hne (show S.price ν < S.price ν + ε / 2 by linarith)
  have hc' : S.Supplied ν c := hc
  filter_upwards [hc' (ε / 2) (by linarith)] with n ⟨α, h2, h3⟩
  exact ⟨α, by linarith, Win.mono h3 (by linarith)⟩

theorem not_supplied {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) : ¬ S.Supplied ν c :=
  fun h => absurd (csInf_le hb h) (not_le.2 hc)

/-- **(6.5)**: below the price there is no window, with a normal near `ν`, at almost all indices. -/
theorem floor_of_lt {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) :
    ∃ ε > 0, ∀ᶠ n in (S.𝒰 : Filter ℕ), ∀ α : ℝ, dist (e (α + π / 2)) ν ≤ ε → ¬ S.Win n α (c + ε) := by
  have h := not_supplied hb hc
  unfold Para.Supplied at h
  push Not at h
  obtain ⟨ε, hε, h1⟩ := h
  exact ⟨ε, hε, h1⟩

/-- **`φ` is lower semicontinuous.** -/
theorem price_lsc {c : ℝ} (hb : BddBelow {c | S.Supplied ν c}) (hc : c < S.price ν) :
    ∃ ε > 0, ∀ ν' : ℝ², (∃ c', S.Supplied ν' c') → dist ν' ν ≤ ε → c ≤ S.price ν' := by
  obtain ⟨ε, hε, h1⟩ := floor_of_lt hb hc
  refine ⟨ε / 2, by linarith, fun ν' hne hd => le_csInf hne fun c' hc' => ?_⟩
  by_contra h2
  have h3 : S.Supplied ν' c' := hc'
  obtain ⟨n, h4, α, h5, h6⟩ := (Filter.Eventually.and h1 (h3 (ε / 2) (by linarith))).exists
  exact h4 α ((dist_triangle _ ν' _).trans (by linarith)) (Win.mono h6 (by linarith))

/- ### The numbers -/

theorem Ok.mono {τ₀ η₁ L₁ r η₁' L₁' r' : ℝ} (h : S.Ok τ₀ η₁ L₁ r) (h1 : η₁ ≤ η₁') (h2 : L₁' ≤ L₁) (h3 : r ≤ r') : S.Ok τ₀ η₁' L₁' r' where
  η_pos := h.η_pos
  η_le := h.η_le.trans h1
  h_pos := h.h_pos
  h_le := h.h_le
  le_h := h.le_h
  L_ge := h2.trans h.L_ge
  B_nonneg := h.B_nonneg
  H_top := h.H_top
  tilt := h.tilt.mono fun _ h4 => h4.trans h3

/-- A tilt that is no coincidence angle is at a positive distance from the direction 0 modulo 60°. -/
theorem tilt_pos {τ₀ : ℝ} (h : NoCoincidence τ₀) : 0 < tiltDist τ₀ 0 := by
  refine lt_of_le_of_ne (tiltDist_nonneg _ _) fun h0 => ?_
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ₀ 0
  rw [← h0] at h2
  have hx : x = 0 := abs_eq_zero.1 h2.symm
  have h3 : latVec τ₀ = latVec 0 := by rw [h1, hx, add_zero, latVec_add_int_mul]
  have h4 : (!₂[0, 2 / √3] : ℝ²) ∈ dualLat 0 := by
    rw [mem_dualLat_iff]
    refine ⟨⟨0, ?_⟩, 1, ?_⟩
    · rw [inner_eq]
      simp
    · rw [inner_eq]
      simp [Real.sin_pi_div_three]
  have h6 : (!₂[0, 2 / √3] : ℝ²) ∈ dualLat τ₀ := by
    rw [mem_dualLat, h3]
    exact h4
  have h7 := congrArg (fun v : ℝ² => v 1) (h _ h4 h6)
  simp at h7

/- ### The bounds -/

/-- Cheap windows exist (the upper half of (6.4)), for `h ≤ 1`. -/
def CheapWindow : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ ∀ (α ℓ h η t : ℝ), 0 < h → h ≤ 1 → 0 ≤ η → 1 ≤ ℓ → L ≤ h * ℓ →
    ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), IsWindow Y 𝒯 α ℓ h η t ∧ windowEx 𝒯 α ℓ h ≤ C * ℓ

/-- The numbers of the lower bound. -/
theorem low_numbers {b K C ω ω₀ η h ℓ x : ℝ} (hb : 0 < b) (hK : K = |C|) (hω₀ : 0 < ω₀) (hω : ω₀ / 2 ≤ ω) (hh : 0 < h) (hhη : h ≤ η)
    (hη : η * (16 * (K + 1)) ≤ b) (hℓ : 4 * K * (2 / ω₀ + 1) / b ≤ ℓ) (hℓ1 : 1 ≤ ℓ)
    (hx : b * ℓ - C * (1 / ω + η * ℓ + η * h * ℓ ^ 2 / (h * ℓ) + h * ℓ + 1) ≤ x) : b / 2 * ℓ ≤ x := by
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg C
  have h0 : 0 < ℓ := by linarith
  have h1 : η * h * ℓ ^ 2 / (h * ℓ) = η * ℓ := by field_simp
  have h2 : 1 / ω ≤ 2 / ω₀ := by
    rw [div_le_div_iff₀ (by linarith) hω₀]
    linarith
  have h3 : h * ℓ ≤ η * ℓ := mul_le_mul_of_nonneg_right hhη h0.le
  have h4 : 0 ≤ 1 / ω := one_div_nonneg.2 (by linarith)
  have h5 : 0 < h * ℓ := mul_pos hh h0
  rw [h1] at hx
  set E := 1 / ω + η * ℓ + η * ℓ + h * ℓ + 1 with hE
  have h6 : E ≤ 2 / ω₀ + 1 + 3 * (η * ℓ) := by linarith
  have h7 : C * E ≤ K * (2 / ω₀ + 1 + 3 * (η * ℓ)) :=
    (mul_le_mul_of_nonneg_right (hK ▸ le_abs_self C) (by linarith)).trans (mul_le_mul_of_nonneg_left h6 hK0)
  rw [div_le_iff₀ hb] at hℓ
  have h8 : η * (16 * (K + 1)) * ℓ ≤ b * ℓ := mul_le_mul_of_nonneg_right hη h0.le
  have h9 : 0 ≤ η * ℓ := by linarith
  have h10 : K * (2 / ω₀ + 1 + 3 * (η * ℓ)) = K * (2 / ω₀ + 1) + 3 * (K * (η * ℓ)) := by ring
  have h11 : η * (16 * (K + 1)) * ℓ = 16 * (K * (η * ℓ)) + 16 * (η * ℓ) := by ring
  have h12 : 4 * K * (2 / ω₀ + 1) = 4 * (K * (2 / ω₀ + 1)) := by ring
  have h13 : 0 ≤ K * (η * ℓ) := mul_nonneg hK0 h9
  rw [h12] at hℓ
  rw [h11] at h8
  rw [h10] at h7
  linarith

/-- The two lattices of a window keep half the distance of `τ₀` from 0. -/
theorem tilt_ge {θ θ' t τ₀ ω₀ x r : ℝ} (hω : ω₀ = tiltDist τ₀ 0) (h1 : tiltDist θ 0 ≤ x) (h2 : tiltDist θ' t ≤ x) (h3 : |t - τ₀| ≤ r)
    (h4 : 2 * x + r ≤ ω₀ / 2) : ω₀ / 2 ≤ tiltDist θ θ' := by
  have h5 := tiltDist_triangle τ₀ t 0
  have h6 := tiltDist_triangle t θ' 0
  have h7 := tiltDist_triangle θ' θ 0
  have h8 := tiltDist_le_abs t τ₀
  rw [tiltDist_comm τ₀ t] at h5
  rw [tiltDist_comm t θ'] at h6
  rw [tiltDist_comm θ' θ] at h7
  linarith

/-- **(6.4)**: `b/2 ≤ φ ≤ C`, and `φ(ν)` is supplied. -/
theorem _root_.E99Hoop.Zigzag.priceBounds_of {b : ℝ} (hb : 0 < b) (hlow : WindowLower b) (hcheap : CheapWindow) : PriceBounds b := by
  obtain ⟨σ₀, hσ₀, C, hlow⟩ := hlow
  obtain ⟨Cc, Lc, hCc, hcheap⟩ := hcheap
  obtain ⟨K, hK⟩ : ∃ K, K = |C| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ abs_nonneg C
  refine ⟨min (min (1 / 8) σ₀) (b / (16 * (K + 1))), by positivity, Cc, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨ω₀, hω⟩ : ∃ ω₀, ω₀ = tiltDist τ₀ 0 := ⟨_, rfl⟩
  have hω₀ : 0 < ω₀ := hω ▸ tilt_pos hτ₀
  have hη8 : η ≤ 1 / 8 := hη1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hησ : η ≤ σ₀ := hη1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηb : η * (16 * (K + 1)) ≤ b := (le_div_iff₀ (by positivity)).1 (hη1.trans (min_le_right _ _))
  have p1 : 0 < 8 / ω₀ := by positivity
  have p2 : 0 ≤ 4 * K * (2 / ω₀ + 1) / b := by positivity
  refine ⟨100 + 8 / ω₀ + 4 * K * (2 / ω₀ + 1) / b, ω₀ / 4, by linarith, fun S hSη hS ν hν => ?_⟩
  have hh := hS.h_pos
  have hhη : S.h ≤ η := hSη ▸ hS.h_le
  have hL := hS.L_ge
  -- something is supplied
  have hsup : S.Supplied ν Cc := by
    intro ε hε
    obtain ⟨β, -, hβ⟩ := exists_e_eq hν
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = max 1 (max S.L Lc / S.h) := ⟨_, rfl⟩
    have h1 : 1 ≤ ℓ := hℓ ▸ le_max_left _ _
    have h2 : max S.L Lc ≤ S.h * ℓ := by
      rw [mul_comm]
      exact (div_le_iff₀ hh).1 (hℓ ▸ le_max_right _ _)
    filter_upwards [hS.H_top.eventually_ge_atTop (ℓ * (1 + S.B) / S.η)] with n hn
    obtain ⟨Y, 𝒯, h3, h4⟩ := hcheap (β - π / 2) ℓ S.h S.η (S.t n) hh (by linarith) hS.η_pos.le h1 ((le_max_right _ _).trans h2)
    refine ⟨β - π / 2, ?_, Y, 𝒯, ℓ, h1, (le_max_left _ _).trans h2, ?_, h3, h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
    · rw [sub_add_cancel, ← hβ, dist_self]
      exact hε.le
    · rw [mul_comm S.η]
      exact (div_le_iff₀ hS.η_pos).1 hn
  -- every supplied cost is at least b/2
  have hlb : ∀ c, S.Supplied ν c → b / 2 ≤ c := by
    intro c hc
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, ⟨α, -, Y, 𝒯, ℓ, h1, h2, -, h4, h5⟩, h6⟩ := ((hc ε hε).and hS.tilt).exists
    rw [hSη] at h4
    have h7 : S.h * ℓ ≤ ℓ := mul_le_of_le_one_left (by linarith) (by linarith)
    have h8 : 0 < ℓ := by linarith
    obtain ⟨θ, o, h9, h10⟩ := h4.up
    obtain ⟨θ', o', h11, h12⟩ := h4.low
    have h13 : η / ℓ ≤ ω₀ / 8 := by
      have q1 : 8 / ω₀ ≤ ℓ := by linarith
      rw [div_le_iff₀ hω₀] at q1
      rw [div_le_iff₀ h8]
      nlinarith
    have h14 : ω₀ / 2 ≤ tiltDist θ θ' := tilt_ge hω h9 h11 h6 (by linarith)
    have h15 := hlow Y 𝒯 h4.sep h4.del 0 α ℓ S.h η (η * S.h * ℓ ^ 2) θ θ' o o' h1 hh (by linarith) (by linarith) hη.le hησ (by positivity)
      (by linarith) h4.clean h10 h12
    have h16 : b / 2 * ℓ ≤ (c + ε) * ℓ := (low_numbers hb hK hω₀ h14 hh hhη hηb (by linarith) h1 h15).trans h5
    exact le_of_mul_le_mul_right h16 h8
  exact ⟨supplied_price ⟨_, hsup⟩, le_csInf ⟨_, hsup⟩ hlb, csInf_le ⟨b / 2, hlb⟩ hsup⟩

end Rd

end

end Zigzag

end E99Hoop
