module

public import E99Hoop.Slim.W3.RayUnit

@[expose] public section

/-!
# The zero shape by rays

* `rnZ`: the numbers of all rays from the shape `(1, 1, √3)` that end in the box `a ∈ θ[x₀, x₁]`, `b₁ ∈ θ[y₀, y₁]`, `b₂ ∈ θ[z₀, z₁]`; **`zero_box`**: those rays;
* `seg`: the least margin on a part of a line, from the margins at its ends; `segU`, `segV`, `segA`: the lines on which `b₁`, `b₂`, `α` varies.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Tree_ E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### The numbers -/

def sZ {F : Type} [Field F] (D b : F) : SB F := shortZ (slow (866 / 1000) (shortZ 1 D b).U) D b

def fZ {F : Type} [Field F] (D t l : F) : SB F := farZ (slow (1 / 2) (farZ 1 D t l).U) D t l

/-- The numbers of the rays from the shape `(1, 1, √3)` that end in a box. -/
def rnZ {F : Type} [Field F] [LinearOrder F] (θ x₀ x₁ y₀ y₁ z₀ z₁ : F) : RN F where
  n1 := sZ (θ * x₁) (θ * y₁)
  n2 := sZ (θ * x₁) (θ * z₁)
  n3 := fZ (θ * x₁) (θ * (y₁ + z₁)) (θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|)
  q1 := θ * (x₁ + y₁)
  q2 := θ * (x₁ + z₁)
  q3 := θ * (2 * x₁ + y₁ + z₁)
  l3 := θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|
  t1p := θ * (x₁ + y₁ + z₁)
  t1m := θ * max |x₀ + z₀ - y₁| |x₁ + z₁ - y₀|
  t2p := θ * max |x₀ + y₀ - z₁| |x₁ + y₁ - z₀|
  t2m := θ * (x₁ + y₁ + z₁)

/- ### A box of rays -/

theorem excess_zero : excess (π / 6) (π / 6) (π / 6) = 0 := by
  rw [excess, circR_thirty, Real.sin_pi_div_six, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ring

theorem sZ_ok {D b Δ β : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ D) (h2 : 0 ≤ β) (h3 : β ≤ b) (hD : D ≤ 1 / 20) (hb : b ≤ 1 / 20) (hU : (shortZ 1 D b).U < 1) :
    SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s)) (sZ D b) (-β) := by
  have hD0 : 0 ≤ D := h0.trans h1
  have hb0 : 0 ≤ b := h2.trans h3
  have hU0 : 0 ≤ (shortZ 1 D b).U := by
    simp only [shortZ, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 866 / 1000) (by norm_num) (show (shortZ 1 D b).U ^ 2 < 1 by nlinarith)
  exact shortZ_ok (slow (866 / 1000) (shortZ 1 D b).U) D b Δ β h0 h1 h2 h3 hD hb s0 s1

theorem fZ_ok {D t l Δ σ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ D) (h2 : 0 ≤ σ) (h3 : σ ≤ t) (h4 : |σ - Δ| ≤ l) (hD : D ≤ 1 / 20) (ht : t ≤ 1 / 10) (hU : (farZ 1 D t l).U < 1) :
    SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s)) (fZ D t l) (Δ - σ) := by
  have hD0 : 0 ≤ D := h0.trans h1
  have ht0 : 0 ≤ t := h2.trans h3
  have hl0 : 0 ≤ l := (abs_nonneg _).trans h4
  have hU0 : 0 ≤ (farZ 1 D t l).U := by
    simp only [farZ, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 1 / 2) (by norm_num) (show (farZ 1 D t l).U ^ 2 < 1 by nlinarith)
  exact farZ_ok (slow (1 / 2) (farZ 1 D t l).U) D t l Δ σ h0 h1 h2 h3 h4 hD ht s0 s1

/-- **All rays from the shape `(1, 1, √3)` into a box.** -/
theorem zero_box {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {θ' θ x₀ x₁ y₀ y₁ z₀ z₁ X Y Z : ℝ} (h0' : 0 < θ') (hθ : θ' ≤ θ) (hx0 : 0 ≤ x₀) (hy0 : 0 ≤ y₀)
    (hz0 : 0 ≤ z₀) (i0 : θ' * x₀ ≤ X) (i1 : X ≤ θ' * x₁) (j0 : θ' * y₀ ≤ Y) (j1 : Y ≤ θ' * y₁) (k0 : θ' * z₀ ≤ Z) (k1 : Z ≤ θ' * z₁) (hD : θ * x₁ ≤ 1 / 20)
    (hY : θ * y₁ ≤ 1 / 20) (hZ : θ * z₁ ≤ 1 / 20) (hU1 : (shortZ 1 (θ * x₁) (θ * y₁)).U < 1) (hU2 : (shortZ 1 (θ * x₁) (θ * z₁)).U < 1)
    (hU3 : (farZ 1 (θ * x₁) (θ * (y₁ + z₁)) (θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|)).U < 1) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁) ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : RClaim (tablePhi ws) (X * l) (Y * l) (Z * l) m₀) (c1 : RClaim (tablePhi ws) X Y Z m₁) {s : ℝ} (s0 : l ≤ s) (s1 : s ≤ 1) :
    RClaim (tablePhi ws) (X * s) (Y * s) (Z * s) 0 := by
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ θ' := h0'.le
  have b0 : 0 ≤ X := (mul_nonneg h0 hx0).trans i0
  have b1 : 0 ≤ Y := (mul_nonneg h0 hy0).trans j0
  have b2 : 0 ≤ Z := (mul_nonneg h0 hz0).trans k0
  have up : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → x ≤ θ * c := fun {x c} i1 i2 => by
    have hc : 0 ≤ c := by
      by_contra hc
      have := mul_neg_of_pos_of_neg h0' (not_le.1 hc)
      linarith
    exact i1.trans (mul_le_mul_of_nonneg_right hθ hc)
  have ua : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → |x| ≤ θ * c := fun {x c} i1 i2 => by
    rw [abs_of_nonneg i2]
    exact up i1 i2
  have far : |Y + Z - X| ≤ θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀| := lin_le h0 hθ (by linarith) (by linarith)
  have x1 := up i1 b0
  have y1 := up j1 b1
  have z1 := up k1 b2
  have t1 := sZ_ok b0 x1 b1 y1 hD hY hU1
  have t2 := sZ_ok b0 x1 b2 z1 hD hZ hU2
  have t3 := fZ_ok (σ := Y + Z) b0 x1 (by linarith) (up (c := y₁ + z₁) (by linarith) (by linarith)) far hD (by linarith) hU3
  have hok : (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁).Ok (X + Y) (X + Z) (-Y) (-Z) (X - (Y + Z)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ua (c := x₁ + y₁) (by linarith) (by linarith)
    · exact ua (c := x₁ + z₁) (by linarith) (by linarith)
    · exact ua (c := 2 * x₁ + y₁ + z₁) (by linarith) (by linarith)
    · show |X - (Y + Z)| ≤ θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|
      rwa [abs_sub_comm]
    · rw [show -(X + Z) + -Y = -(X + Y + Z) by ring, abs_neg]
      exact ua (c := x₁ + y₁ + z₁) (by linarith) (by linarith)
    · rw [show -(X + Z) - -Y = -(X + Z - Y) by ring, abs_neg]
      exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact ua (c := x₁ + y₁ + z₁) (by linarith) (by linarith)
  have pos : ∀ {β t : ℝ}, 0 ≤ β → β ≤ 1 / 20 → 0 ≤ t → t ≤ 1 → 0 < Real.sin (π / 6 + (X + β) * t) := fun {β t} i0 i1 i2 i3 => by
    have k1 : 0 ≤ (X + β) * t := by positivity
    have k2 : (X + β) * t ≤ X + β := by nlinarith
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < circR (π / 6 + X * t) := fun {t} i2 i3 => by
    have k := pos (β := 0) le_rfl (by norm_num) i2 i3
    rw [add_zero] at k
    rw [circR]
    positivity
  have h := ray_claim hK t1 t2 (t3.congr fun t => ?_) hok
    (fun t i0 i1 => ⟨mul_pos (hR i0 i1) (pos b1 (y1.trans hY) i0 i1), mul_pos (hR i0 i1) (pos b2 (z1.trans hZ) i0 i1), ?_⟩) (fun O ω => ?_) l0 l1 hL e0 e1
    (show Claim (tablePhi ws) (π / 6 + X * l) (π / 6 + (X + Y) * l) (π / 6 + (X + Z) * l) m₀ by
      rw [RClaim] at c0
      rwa [show π / 6 + (X + Y) * l = π / 6 + X * l + Y * l by ring, show π / 6 + (X + Z) * l = π / 6 + X * l + Z * l by ring])
    (show Claim (tablePhi ws) (π / 6 + X * 1) (π / 6 + (X + Y) * 1) (π / 6 + (X + Z) * 1) m₁ by
      rw [RClaim] at c1
      rwa [show π / 6 + (X + Y) * 1 = π / 6 + X + Y by ring, show π / 6 + (X + Z) * 1 = π / 6 + X + Z by ring, mul_one]) s0 s1
  · rw [RClaim]
    rwa [show π / 6 + (X + Y) * s = π / 6 + X * s + Y * s by ring, show π / 6 + (X + Z) * s = π / 6 + X * s + Z * s by ring] at h
  · rw [show π - (π / 6 + (X + Y) * t) - (π / 6 + (X + Z) * t) = π - (π / 3 + (2 * X + (Y + Z)) * t) by ring, Real.sin_pi_sub]
  · have k1 : 0 ≤ (X + Y) * t := by positivity
    have k2 : (X + Y) * t ≤ X + Y := by nlinarith
    have k3 : 0 ≤ (X + Z) * t := by positivity
    have k4 : (X + Z) * t ≤ X + Z := by nlinarith
    exact mul_pos (hR i0 i1) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [Tip5.Geo_.circ_zero, excess_zero]

/- ### The least margin on a part of a line -/

/-- At most `(1 - t)m₀ + t·m₁ - 4L·t(1 - t)` for `t ∈ [t₀, t₁]`. -/
def seg {F : Type} [Field F] [LinearOrder F] (m₀ m₁ L t₀ t₁ : F) : F :=
  let σ : F := (t₀ + t₁) / 2
  min ((1 - t₀) * m₀ + t₀ * m₁ - 4 * L * (σ ^ 2 + t₀ * (1 - 2 * σ))) ((1 - t₁) * m₀ + t₁ * m₁ - 4 * L * (σ ^ 2 + t₁ * (1 - 2 * σ)))

theorem seg_le {m₀ m₁ L t₀ t₁ t : ℝ} (hL : 0 ≤ L) (h0 : t₀ ≤ t) (h1 : t ≤ t₁) : seg m₀ m₁ L t₀ t₁ ≤ (1 - t) * m₀ + t * m₁ - 4 * L * (t * (1 - t)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (t₀ + t₁) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = m₁ - m₀ - 4 * L * (1 - 2 * σ) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = m₀ - 4 * L * σ ^ 2 := ⟨_, rfl⟩
  have e0 : (1 - t₀) * m₀ + t₀ * m₁ - 4 * L * (σ ^ 2 + t₀ * (1 - 2 * σ)) = d + t₀ * c := by rw [hc, hd]; ring
  have e1 : (1 - t₁) * m₀ + t₁ * m₁ - 4 * L * (σ ^ 2 + t₁ * (1 - 2 * σ)) = d + t₁ * c := by rw [hc, hd]; ring
  have e2 : (1 - t) * m₀ + t * m₁ - 4 * L * (t * (1 - t)) = d + t * c + 4 * L * (t - σ) ^ 2 := by rw [hc, hd]; ring
  have k : 0 ≤ 4 * L * (t - σ) ^ 2 := by positivity
  have es : seg m₀ m₁ L t₀ t₁ = min (d + t₀ * c) (d + t₁ * c) := by
    simp only [seg]
    rw [← hσ, e0, e1]
  rw [es, e2]
  rcases le_total 0 c with hc0 | hc0
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- In the form of the line lemmas. -/
theorem seg_line {p q x M m₀ m₁ L t₀ t₁ : ℝ} (hpq : p < q) (hM : 0 ≤ M) (hL : (q - p) ^ 2 / 8 * M ≤ L) (h0 : t₀ * (q - p) ≤ x - p) (h1 : x - p ≤ t₁ * (q - p))
    (hx0 : p ≤ x) (hx1 : x ≤ q) : seg m₀ m₁ L t₀ t₁ ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x - p) / (q - p) := ⟨_, rfl⟩
  have ex : x - p = t * (q - p) := by
    rw [ht]
    field_simp
  have ey : q - x = (1 - t) * (q - p) := by linarith
  have L0 : 0 ≤ L := le_trans (by positivity) hL
  have t0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hw.le
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one hw]
    linarith
  rw [ex] at h0 h1
  refine (seg_le L0 (le_of_mul_le_mul_right h0 hw) (le_of_mul_le_mul_right h1 hw)).trans ?_
  rw [ex, ey]
  have e1 : ((1 - t) * (q - p) * m₀ + t * (q - p) * m₁) / (q - p) = (1 - t) * m₀ + t * m₁ := by field_simp
  have e2 : M * (t * (q - p) * ((1 - t) * (q - p))) / 2 = 4 * ((q - p) ^ 2 / 8 * M) * (t * (1 - t)) := by ring
  rw [e1, e2]
  have k := mul_le_mul_of_nonneg_right hL (mul_nonneg t0 (by linarith : 0 ≤ 1 - t))
  linarith

section lines

variable {ws : List WaveCoef} {C : StepConst}

/-- `b₁` runs over `[0, v]`. -/
theorem segU (hC : StepBounds ws C) (hB : LineBLemma ws C) {x v y z m₀ m₁ L t₀ t₁ : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hz : 0 ≤ z) (hsum : 3 * x + v + z ≤ π / 2)
    (hL : v ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L) (c0 : RClaim (tablePhi ws) x 0 z m₀) (c1 : RClaim (tablePhi ws) x v z m₁) (h0 : t₀ * v ≤ y) (h1 : y ≤ t₁ * v)
    (y0 : 0 ≤ y) (y1 : y ≤ v) : RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have h := hB (π / 6 + x) (π / 6 + x + z) (π / 6 + x + 0) (π / 6 + x + v) m₀ m₁ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) c0 c1 (π / 6 + x + y) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  have e : π / 6 + x + v - (π / 6 + x + 0) = v := by ring
  have e' : π / 6 + x + y - (π / 6 + x + 0) = y := by ring
  exact seg_line (by linarith) (boundB_nonneg hC (circR_nonneg (by linarith) (by linarith)).1) (by rwa [e]) (by rwa [e, e']) (by rwa [e, e']) (by linarith) (by linarith)

/-- `b₂` runs over `[0, v]`. -/
theorem segV (hC : StepBounds ws C) (hB : LineBLemma ws C) {x v y z m₀ m₁ L t₀ t₁ : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hy : 0 ≤ y) (hsum : 3 * x + y + v ≤ π / 2)
    (hL : v ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L) (c0 : RClaim (tablePhi ws) x y 0 m₀) (c1 : RClaim (tablePhi ws) x y v m₁) (h0 : t₀ * v ≤ z) (h1 : z ≤ t₁ * v)
    (z0 : 0 ≤ z) (z1 : z ≤ v) : RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have turn : ∀ ζ μ : ℝ, RClaim (tablePhi ws) x y ζ μ →
      Claim (tablePhi ws) (π / 6 + x) (π - (π / 6 + x + y) - (π / 6 + x + ζ)) (π / 6 + x + y) μ := by
    intro ζ μ hc
    have h2 := (E99Hoop.PairCert.Claim.rot (E99Hoop.PairCert.Claim.rot hc))
    rwa [show π - (π / 6 + x + ζ) - (π - (π / 6 + x + y) - (π / 6 + x + ζ)) = π / 6 + x + y by ring] at h2
  have h := hB (π / 6 + x) (π / 6 + x + y) (π - (π / 6 + x + y) - (π / 6 + x + v)) (π - (π / 6 + x + y) - (π / 6 + x + 0)) m₁ m₀ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (turn _ _ c1) (turn _ _ c0) (π - (π / 6 + x + y) - (π / 6 + x + z)) (by linarith)
    (by linarith)
  have h2 := E99Hoop.PairCert.Claim.rot h
  rw [show π - (π - (π / 6 + x + y) - (π / 6 + x + z)) - (π / 6 + x + y) = π / 6 + x + z by ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 := seg_line (p := 0) (q := v) (x := z) (M := boundB C (circR (π / 6 + x))) (L := L) (m₀ := m₀) (m₁ := m₁) (t₀ := t₀) (t₁ := t₁) hv
    (boundB_nonneg hC (circR_nonneg (by linarith : π / 6 ≤ π / 6 + x) (by linarith)).1) (by rwa [sub_zero]) (by rwa [sub_zero, sub_zero]) (by rwa [sub_zero, sub_zero]) z0 z1
  refine h3.trans (le_of_eq ?_)
  rw [show π - (π / 6 + x + y) - (π / 6 + x + 0) - (π - (π / 6 + x + y) - (π / 6 + x + v)) = v - 0 by ring]
  ring

/-- `α` runs over `[30°, 30° + a]`. -/
theorem segA (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) {a v x y z m₀ m₁ L t₀ t₁ : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hyv : y ≤ v)
    (hz : 0 ≤ z) (hzv : z ≤ v) (hsum : 3 * a + (v + v) ≤ π / 2) (hv : v < π / 3) (hL : a ^ 2 / 8 * boundA C (π / 6) (π / 6 + a) v v 0 (v + v) ≤ L)
    (c0 : RClaim (tablePhi ws) 0 y z m₀) (c1 : RClaim (tablePhi ws) a y z m₁) (h0 : t₀ * a ≤ x) (h1 : x ≤ t₁ * a) (x0 : 0 ≤ x) (x1 : x ≤ a) :
    RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have h := hA (π / 6) (π / 6 + a) y z v v 0 (v + v) m₀ m₁ le_rfl (by linarith) hy hyv hz hzv le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by rw [RClaim] at c0; rwa [add_zero] at c0) c1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  have e : π / 6 + a - π / 6 = a := by ring
  have e' : π / 6 + x - π / 6 = x := by ring
  exact seg_line (by linarith) (boundA_nonneg hC hF le_rfl (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith))
    (by rwa [e]) (by rwa [e, e']) (by rwa [e, e']) (by linarith) (by linarith)

end lines

end

end E99Hoop.Slim.W3
