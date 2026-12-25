module

public import E99Hoop.Slim.W3.Interp3
public import E99Hoop.Slim.W3.SideCub
public import E99Hoop.Slim.S18.Lev2Both
public import E99Hoop.Slim.S18.Lev2Far
public import E99Hoop.Slim.S04.Tip5Geo
public import E99Hoop.Slim.S04.Cover

@[expose] public section

/-!
# The two tips by rays: one ray

* `RN`, `rayP`: the numbers of a ray and the bound of the third derivative made of them; `sq x y ≥ √(x² + y²)`, one step of Newton's method in the field;
* `ray_third`: `F - ex` along a ray, midpoint and direction of the far side fixed, is on `[0, 1]` a function with four derivatives, the third at most `rayP K x`;
* **`ray_claim`**: when the sum at the tip is the excess exactly, the margins `m₀` at `s = l` and `m₁` at `s = 1` leave the margin 0 at every `s` between.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### The numbers -/

/-- At least `√(x² + y²)` for `x, y ≥ 0`: one step of Newton's method from `max + 5/12 min`. -/
def sq {F : Type} [Field F] [LinearOrder F] (x y : F) : F :=
  let r : F := max x y + 5 / 12 * min x y
  (r + (x ^ 2 + y ^ 2) / r) / 2

theorem sq_ok {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ sq x y ∧ x ^ 2 + y ^ 2 ≤ sq x y ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max x y + 5 / 12 * min x y := ⟨_, rfl⟩
  have h0 : x ≤ r ∧ y ≤ r := by
    have h1 := le_max_left x y
    have h2 := le_max_right x y
    have h3 : 0 ≤ min x y := le_min hx hy
    constructor <;> linarith only [h1, h2, h3, hr]
  have e : sq x y = (r + (x ^ 2 + y ^ 2) / r) / 2 := by rw [sq, hr]
  have hr0 : 0 ≤ r := hx.trans h0.1
  rw [e]
  refine ⟨by positivity, ?_⟩
  rcases hr0.eq_or_lt with h | h
  · have ex : x = 0 := le_antisymm (h0.1.trans h.symm.le) hx
    have ey : y = 0 := le_antisymm (h0.2.trans h.symm.le) hy
    rw [ex, ey]
    calc (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by norm_num
      _ ≤ _ := sq_nonneg _
  · have h1 : r * ((x ^ 2 + y ^ 2) / r) = x ^ 2 + y ^ 2 := by field_simp
    nlinarith only [h1, sq_nonneg (r - (x ^ 2 + y ^ 2) / r)]

/-- The numbers of a ray: the three half lengths; bounds `q1`, `q2`, `q3` of the speeds of `A₁`, `A₂`, `A₃`; `l3` of the speed of the far side's angle at the tip; `t1p`, `t1m`
(`t2p`, `t2m`) of the speeds at the tip of the two directions of side 1 (side 2). -/
structure RN (F : Type) where
  n1 : SB F
  n2 : SB F
  n3 : SB F
  q1 : F
  q2 : F
  q3 : F
  l3 : F
  t1p : F
  t1m : F
  t2p : F
  t2m : F

/-- The third derivative of the excess `2·h₁·h₂·sin A₃`. -/
def x3F {F : Type} [Field F] (m n : SB F) (q : F) : F :=
  2 * ((m.H3 * n.U + 3 * (m.H2 * n.H1) + 3 * (m.H1 * n.H2) + m.U * n.H3) * 1 + 3 * ((m.H2 * n.U + 2 * (m.H1 * n.H1) + m.U * n.H2) * q) +
    3 * ((m.H1 * n.U + m.U * n.H1) * q ^ 2) + m.U * n.U * q ^ 3)

/-- A short side with the numbers `n`; its midpoint moves with the other short side `o`, whose direction has the speed `q`. -/
def sideP {F : Type} [Field F] [LinearOrder F] (K : K3 F) (n o : SB F) (q tp tm : F) : F :=
  let a : F := 2 * sq o.H1 (o.U * q)
  let C2 : F := o.H2 + 2 * o.H1 * q + o.U * q ^ 2
  let C3 : F := o.H3 + 3 * o.H2 * q + 3 * o.H1 * q ^ 2 + o.U * q ^ 3
  (pr K (tp + n.e2) (tm + n.e2) a (sq a (tm + n.e2)) n.e2 n.e3 C2 C3 + pr K (tm + n.e2) (tp + n.e2) a (sq a (tp + n.e2)) n.e2 n.e3 C2 C3) / 2

/-- **The bound of the third derivative along a ray.** -/
def rayP {F : Type} [Field F] [LinearOrder F] (K : K3 F) (x : RN F) : F :=
  pr K (x.l3 + x.n3.e2) (x.l3 + x.n3.e2) 0 (x.l3 + x.n3.e2) x.n3.e2 x.n3.e3 0 0 + sideP K x.n1 x.n2 x.q1 x.t1p x.t1m + sideP K x.n2 x.n1 x.q2 x.t2p x.t2m +
    x3F x.n1 x.n2 x.q3

/-- The numbers bound the ray with the speeds `p₁`, `p₂` of `A₁`, `A₂` and the speeds `b₁`, `b₂`, `b₃` of the three angles at the tip. -/
structure RN.Ok (x : RN ℝ) (p₁ p₂ b₁ b₂ b₃ : ℝ) : Prop where
  q1 : |p₁| ≤ x.q1
  q2 : |p₂| ≤ x.q2
  q3 : |p₁ + p₂| ≤ x.q3
  l3 : |b₃| ≤ x.l3
  t1p : |-p₂ + b₁| ≤ x.t1p
  t1m : |-p₂ - b₁| ≤ x.t1m
  t2p : |p₁ + b₂| ≤ x.t2p
  t2m : |p₁ - b₂| ≤ x.t2m

/- ### The path -/

namespace Ray3_

theorem chain_sin (c q : ℝ) : TurnH.Chain4 (fun s : ℝ => Real.sin (c + q * s)) (fun s : ℝ => q * Real.cos (c + q * s)) (fun s : ℝ => -(q ^ 2 * Real.sin (c + q * s)))
    (fun s : ℝ => -(q ^ 3 * Real.cos (c + q * s))) (fun s : ℝ => q ^ 4 * Real.sin (c + q * s)) := by
  have d : ∀ s : ℝ, HasDerivAt (fun x : ℝ => c + q * x) q s := fun s => (((hasDerivAt_id' s).const_mul q).const_add c).congr_deriv (mul_one q)
  have ds : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.sin (c + q * x)) (q * Real.cos (c + q * s)) s := fun s => (d s).sin.congr_deriv (by ring)
  have dc : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.cos (c + q * x)) (-(q * Real.sin (c + q * s))) s := fun s => (d s).cos.congr_deriv (by ring)
  exact ⟨ds, fun s => ((dc s).const_mul q).congr_deriv (by ring), fun s => ((ds s).const_mul (q ^ 2)).neg.congr_deriv (by ring),
    fun s => ((dc s).const_mul (q ^ 3)).neg.congr_deriv (by ring)⟩

theorem mb {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem ab {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y := (abs_add_le _ _).trans (add_le_add hx hy)

theorem mc {x X : ℝ} (c : ℝ) (hc : 0 ≤ c) (hx : |x| ≤ X) : |c * x| ≤ c * X := by
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hx hc

/-- The share of the excess. -/
theorem x3_le {m n : SB ℝ} {q f0 f1 f2 f3 g0 g1 g2 g3 k0 k1 k2 k3 : ℝ} (a0 : |f0| ≤ m.U) (a1 : |f1| ≤ m.H1) (a2 : |f2| ≤ m.H2) (a3 : |f3| ≤ m.H3)
    (b0 : |g0| ≤ n.U) (b1 : |g1| ≤ n.H1) (b2 : |g2| ≤ n.H2) (b3 : |g3| ≤ n.H3) (c0 : |k0| ≤ 1) (c1 : |k1| ≤ q) (c2 : |k2| ≤ q ^ 2) (c3 : |k3| ≤ q ^ 3) :
    |2 * ((f3 * g0 + 3 * (f2 * g1) + 3 * (f1 * g2) + f0 * g3) * k0 + 3 * ((f2 * g0 + 2 * (f1 * g1) + f0 * g2) * k1) + 3 * ((f1 * g0 + f0 * g1) * k2) +
      f0 * g0 * k3)| ≤ x3F m n q := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact mc 2 h2 (ab (ab (ab (mb (ab (ab (ab (mb a3 b0) (mc 3 h3 (mb a2 b1))) (mc 3 h3 (mb a1 b2))) (mb a0 b3)) c0)
    (mc 3 h3 (mb (ab (ab (mb a2 b0) (mc 2 h2 (mb a1 b1))) (mb a0 b2)) c1))) (mc 3 h3 (mb (ab (mb a1 b0) (mb a0 b1)) c2))) (mb (mb a0 b0) c3))

/-- The bounds of a midpoint `m - h•e(φ)` from those of `h` and of the speed of `φ`. -/
theorem mid_le {o : SB ℝ} {h0 h1 h2 h3 p q : ℝ} (a0 : |h0| ≤ o.U) (a1 : |h1| ≤ o.H1) (a2 : |h2| ≤ o.H2) (a3 : |h3| ≤ o.H3) (hp : |p| ≤ q) :
    0 ≤ 2 * sq o.H1 (o.U * q) ∧ 4 * (h1 ^ 2 + (h0 * p) ^ 2) ≤ (2 * sq o.H1 (o.U * q)) ^ 2 ∧
      |h2| + 2 * |h1| * |p| + |h0| * p ^ 2 ≤ o.H2 + 2 * o.H1 * q + o.U * q ^ 2 ∧
      |h3| + 3 * |h2| * |p| + 3 * |h1| * p ^ 2 + |h0| * |p| ^ 3 ≤ o.H3 + 3 * o.H2 * q + 3 * o.H1 * q ^ 2 + o.U * q ^ 3 := by
  have q0 : 0 ≤ q := (abs_nonneg _).trans hp
  have u0 : 0 ≤ o.U := (abs_nonneg _).trans a0
  have u1 : 0 ≤ o.H1 := (abs_nonneg _).trans a1
  have u2 : 0 ≤ o.H2 := (abs_nonneg _).trans a2
  obtain ⟨s0, s1⟩ := sq_ok u1 (mul_nonneg u0 q0)
  have hp2 : p ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (abs_nonneg p) hp 2
  refine ⟨by linarith only [s0], ?_, ?_, ?_⟩
  · have k1 : h1 ^ 2 ≤ o.H1 ^ 2 := by
      rw [← sq_abs h1]
      exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have k2 : (h0 * p) ^ 2 ≤ (o.U * q) ^ 2 := by
      rw [← sq_abs (h0 * p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (mb a0 hp) 2
    have k3 : (2 * sq o.H1 (o.U * q)) ^ 2 = 4 * sq o.H1 (o.U * q) ^ 2 := by ring
    rw [k3]
    linarith only [k1, k2, s1]
  · gcongr
  · gcongr

end Ray3_

open Ray3_ S18 S18.Far in
/-- **`F - ex` along a ray**, in third order. -/
theorem ray_third {ws : List WaveCoef} {K : K3 ℝ} (hw : Three ws K) {α₀ Δ p₁ p₂ b₁ b₂ b₃ : ℝ} {x : RN ℝ}
    (s1 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s)) x.n1 b₁)
    (s2 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s)) x.n2 b₂)
    (s3 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) x.n3 b₃) (hx : x.Ok p₁ p₂ b₁ b₂ b₃)
    (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s) ∧ 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s) ∧
      0 < circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) (m : ℝ²) (ψ : ℝ) :
    ∃ G G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 G G1 G2 G3 G4 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      G s = circSum (tablePhi ws) (m - (circR (α₀ + Δ * s) * Real.cos (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) • e ψ) (ψ - (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)))
          (α₀ + Δ * s) (α₀ + p₁ * s) (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)) - excess (α₀ + Δ * s) (α₀ + p₁ * s) (α₀ + p₂ * s) ∧ |G3 s| ≤ rayP K x := by
  obtain ⟨h₁, h₁1, h₁2, h₁3, h₁4, B₁, B₁1, B₁2, B₁3, B₁4, cH1, cB1, k1⟩ := s1
  obtain ⟨h₂, h₂1, h₂2, h₂3, h₂4, B₂, B₂1, B₂2, B₂3, B₂4, cH2, cB2, k2⟩ := s2
  obtain ⟨h₃, h₃1, h₃2, h₃3, h₃4, B₃, B₃1, B₃2, B₃3, B₃4, cH3, cB3, k3⟩ := s3
  obtain ⟨F1, F2, F3, F4, cF, bF⟩ := sideCub ws K hw m 0 0 (ψ + π / 2) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) B₃ B₃1 B₃2 B₃3 B₃4
    (const_chain 0) cB3
  obtain ⟨G1, G2, G3, G4, cG, bG⟩ := sideCub ws K hw m (ψ + α₀ - π / 2) p₁ (ψ + (π - α₀) + π / 2) (-p₂) h₂ h₂1 h₂2 h₂3 h₂4 B₁ B₁1 B₁2 B₁3 B₁4 cH2 cB1
  obtain ⟨J1, J2, J3, J4, cJ, bJ⟩ := sideCub ws K hw m (ψ - α₀ + π / 2) (-p₂) (ψ + (π + α₀) + π / 2) p₁ h₁ h₁1 h₁2 h₁3 h₁4 B₂ B₂1 B₂2 B₂3 B₂4 cH1 cB2
  have cX := ((chain_prod (chain_prod cH1 cH2) (chain_sin (π - α₀ - α₀) (-(p₁ + p₂)))).const_mul (-2)).add (const_chain (√3 / 4))
  refine ⟨_, _, _, _, _, ((cF.add cG).add cJ).add cX, fun s h0 h1 => ⟨?_, ?_⟩⟩
  · obtain ⟨a1, a2, a3, -⟩ := k1 s h0 h1
    obtain ⟨d1, d2, d3, -⟩ := k2 s h0 h1
    obtain ⟨f1, f2, f3, -⟩ := k3 s h0 h1
    obtain ⟨u1, u2, u3⟩ := hpos s h0 h1
    simp only at a1 a2 a3 d1 d2 d3 f1 f2 f3
    have key : ∀ {c : ℝ}, 0 < c → |c| < 1 → |Real.arccos c| < π / 2 ∧ Real.cos (Real.arccos c) = c := fun {c} c0 c1 => by
      have h := abs_lt.1 c1
      refine ⟨?_, Real.cos_arccos h.1.le h.2.le⟩
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact Real.arccos_lt_pi_div_two.2 c0
    obtain ⟨v1, w1⟩ := key u1 a3
    obtain ⟨v2, w2⟩ := key u2 d3
    obtain ⟨v3, w3⟩ := key u3 f3
    rw [TipH.circSum_moved ws m ψ v1 v2 v3 w1 w2 w3, ← a2, ← d2, ← f2, ← a1, ← d1, excess]
    have e1 : m - (0 : ℝ) • e (0 + 0 * s) = m := by rw [zero_smul, sub_zero]
    have e2 : 2 * circR (α₀ + Δ * s) ^ 2 * (Real.sin (α₀ + p₁ * s) * Real.sin (α₀ + p₂ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) =
        2 * (h₁ s * h₂ s * Real.sin (π - α₀ - α₀ + -(p₁ + p₂) * s)) := by
      rw [a1, d1, show π - α₀ - α₀ + -(p₁ + p₂) * s = π - (α₀ + p₁ * s) - (α₀ + p₂ * s) by ring]
      ring
    rw [e1, e2, show ψ + π / 2 + 0 * s = ψ + π / 2 by ring, show ψ + α₀ - π / 2 + p₁ * s = ψ + (α₀ + p₁ * s) - π / 2 by ring,
      show ψ + (π - α₀) + π / 2 + -p₂ * s = ψ + (π - (α₀ + p₂ * s)) + π / 2 by ring, show ψ - α₀ + π / 2 + -p₂ * s = ψ - (α₀ + p₂ * s) + π / 2 by ring,
      show ψ + (π + α₀) + π / 2 + p₁ * s = ψ + (π + (α₀ + p₁ * s)) + π / 2 by ring]
    ring
  · obtain ⟨-, -, -, a0, a1, a2, a3, x1, x2, x3⟩ := k1 s h0 h1
    obtain ⟨-, -, -, d0, d1, d2, d3, y1, y2, y3⟩ := k2 s h0 h1
    obtain ⟨-, -, -, -, -, -, -, z1, z2, z3⟩ := k3 s h0 h1
    simp only at a0 d0
    obtain ⟨hs1, -⟩ := k1 s h0 h1
    obtain ⟨hs2, -⟩ := k2 s h0 h1
    simp only at hs1 hs2
    rw [← hs1] at a0
    rw [← hs2] at d0
    have tr : ∀ {t b b' c t' : ℝ}, |t + b| ≤ t' → |b' - b| ≤ c → |t + b'| ≤ t' + c := fun {t b b' c t'} i1 i2 => by
      rw [show t + b' = t + b + (b' - b) by ring]
      exact ab i1 i2
    have tr' : ∀ {t b b' c t' : ℝ}, |t - b| ≤ t' → |b' - b| ≤ c → |t - b'| ≤ t' + c := fun {t b b' c t'} i1 i2 => by
      rw [show t - b' = t - b + -(b' - b) by ring]
      exact ab i1 (by rwa [abs_neg])
    -- the far side
    have hE : |0 + B₃1 s| ≤ x.l3 + x.n3.e2 := tr (by rw [zero_add]; exact hx.l3) z1
    have hE' : |0 - B₃1 s| ≤ x.l3 + x.n3.e2 := tr' (by rw [zero_sub, abs_neg]; exact hx.l3) z1
    have E0 : 0 ≤ x.l3 + x.n3.e2 := (abs_nonneg _).trans hE
    have r1 := bF s _ _ _ _ 0 0 0 _ _ hE hE' z2 z3 le_rfl (by norm_num) (by norm_num) (by norm_num) E0 (by linarith) E0 (by linarith)
    -- side 1
    obtain ⟨i0, i1, i2, i3⟩ := mid_le d0 d1 d2 d3 hx.q1
    have t1 := tr hx.t1p x1
    have t2 := tr' hx.t1m x1
    obtain ⟨j0, j1⟩ := sq_ok i0 ((abs_nonneg _).trans t2)
    obtain ⟨j2, j3⟩ := sq_ok i0 ((abs_nonneg _).trans t1)
    have r2 := bG s _ _ _ _ _ _ _ _ _ t1 t2 x2 x3 i0 i1 i2 i3 j0 j1 j2 j3
    -- side 2
    obtain ⟨i0, i1, i2, i3⟩ := mid_le (p := -p₂) (q := x.q2) a0 a1 a2 a3 (by rw [abs_neg]; exact hx.q2)
    have t1 := tr hx.t2p y1
    have t2 := tr' hx.t2m y1
    obtain ⟨j0, j1⟩ := sq_ok i0 ((abs_nonneg _).trans t2)
    obtain ⟨j2, j3⟩ := sq_ok i0 ((abs_nonneg _).trans t1)
    have r3 := bJ s _ _ _ _ _ _ _ _ _ t1 t2 y2 y3 i0 i1 i2 i3 j0 j1 j2 j3
    -- the excess
    have hq : |-(p₁ + p₂)| ≤ x.q3 := by
      rw [abs_neg]
      exact hx.q3
    have hs : ∀ t : ℝ, |Real.sin t| ≤ 1 := Real.abs_sin_le_one
    have hc : ∀ t : ℝ, |Real.cos t| ≤ 1 := Real.abs_cos_le_one
    have pw : ∀ n : ℕ, |(-(p₁ + p₂)) ^ n| ≤ x.q3 ^ n := fun n => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hq n
    have r4 := x3_le (q := x.q3) a0 a1 a2 a3 d0 d1 d2 d3 (hs (π - α₀ - α₀ + -(p₁ + p₂) * s))
      (k1 := -(p₁ + p₂) * Real.cos (π - α₀ - α₀ + -(p₁ + p₂) * s)) (by simpa using mb hq (hc (π - α₀ - α₀ + -(p₁ + p₂) * s)))
      (k2 := -((-(p₁ + p₂)) ^ 2 * Real.sin (π - α₀ - α₀ + -(p₁ + p₂) * s))) (by rw [abs_neg]; simpa using mb (pw 2) (hs (π - α₀ - α₀ + -(p₁ + p₂) * s)))
      (k3 := -((-(p₁ + p₂)) ^ 3 * Real.cos (π - α₀ - α₀ + -(p₁ + p₂) * s))) (by rw [abs_neg]; simpa using mb (pw 3) (hc (π - α₀ - α₀ + -(p₁ + p₂) * s)))
    rw [← abs_neg] at r4
    have r5 := ab (ab (ab r1 r2) r3) r4
    simp only [rayP, sideP]
    refine le_trans (le_of_eq (congrArg abs ?_)) (r5.trans (le_of_eq ?_))
    · ring
    · ring

/- ### From two shapes of a ray to those between them -/

/-- **Two shapes of a ray.** `L` is the loss: `(1 - l)²/24` of the bound of the third derivative. The margin `κ²L·l` at `s = l` and `(2 - κ)²L` at `s = 1` leave the margin 0 between. -/
theorem ray_claim {ws : List WaveCoef} {K : K3 ℝ} (hw : Three ws K) {α₀ Δ p₁ p₂ b₁ b₂ b₃ : ℝ} {x : RN ℝ}
    (s1 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s)) x.n1 b₁)
    (s2 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s)) x.n2 b₂)
    (s3 : SideBd (fun s : ℝ => circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s))) x.n3 b₃) (hx : x.Ok p₁ p₂ b₁ b₂ b₃)
    (hpos : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₁ * s) ∧ 0 < circR (α₀ + Δ * s) * Real.sin (α₀ + p₂ * s) ∧
      0 < circR (α₀ + Δ * s) * Real.sin (π - (α₀ + p₁ * s) - (α₀ + p₂ * s)))
    (htip : ∀ (O : ℝ²) (ω : ℝ), circSum (tablePhi ws) O ω α₀ α₀ (π - α₀ - α₀) = excess α₀ α₀ α₀) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K x ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : Claim (tablePhi ws) (α₀ + Δ * l) (α₀ + p₁ * l) (α₀ + p₂ * l) m₀) (c1 : Claim (tablePhi ws) (α₀ + Δ * 1) (α₀ + p₁ * 1) (α₀ + p₂ * 1) m₁)
    {s : ℝ} (hs0 : l ≤ s) (hs1 : s ≤ 1) : Claim (tablePhi ws) (α₀ + Δ * s) (α₀ + p₁ * s) (α₀ + p₂ * s) 0 := by
  intro O ω
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (α₀ + p₁ * s) - (α₀ + p₂ * s) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ², M = O + (circR (α₀ + Δ * s) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨G, G1, G2, G3, G4, cG, hG⟩ := ray_third hw s1 s2 s3 hx hpos M ψ
  have g0 : G 0 = 0 := by
    rw [(hG 0 le_rfl zero_le_one).1]
    simp only [mul_zero, add_zero]
    rw [htip, sub_self]
  have gl : G l ≤ -m₀ := by
    rw [(hG l l0.le l1.le).1]
    linarith [c0 (M - (circR (α₀ + Δ * l) * Real.cos (π - (α₀ + p₁ * l) - (α₀ + p₂ * l))) • e ψ) (ψ - (π - (α₀ + p₁ * l) - (α₀ + p₂ * l)))]
  have g1 : G 1 ≤ -m₁ := by
    rw [(hG 1 zero_le_one le_rfl).1]
    linarith [c1 (M - (circR (α₀ + Δ * 1) * Real.cos (π - (α₀ + p₁ * 1) - (α₀ + p₂ * 1))) • e ψ) (ψ - (π - (α₀ + p₁ * 1) - (α₀ + p₂ * 1)))]
  have hP : 0 ≤ rayP K x := (abs_nonneg _).trans (hG 0 le_rfl zero_le_one).2
  have h := interp3 G G1 G2 G3 G4 (rayP K x) l cG g0 l0 l1 (fun t t0 t1 => (hG t t0 t1).2) s hs0 hs1
  have hb := Cov_.bend (m₀ := m₀ / l) (m₁ := m₁) (L := L) (M := rayP K x / 3) (κ := κ) l1 hs0 hs1 (by positivity) (le_trans (le_of_eq (by ring)) hL)
    ((le_div_iff₀ l0).2 e0) e1
  have hs : 0 < s := l0.trans_le hs0
  have hd : 0 < 1 - l := by linarith
  have k1 : ((1 - s) * (G l / l) + (s - l) * G 1) / (1 - l) ≤ -(((1 - s) * (m₀ / l) + (s - l) * m₁) / (1 - l)) := by
    rw [← neg_div, div_le_div_iff_of_pos_right hd]
    have i1 : G l / l ≤ -(m₀ / l) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right gl l0.le
    have i2 := mul_le_mul_of_nonneg_left i1 (by linarith : 0 ≤ 1 - s)
    have i3 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ s - l)
    linarith
  have k2 := mul_le_mul_of_nonneg_left (k1.trans (by linarith : _ ≤ -(rayP K x / 3 * ((s - l) * (1 - s)) / 2))) hs.le
  have hGs : G s ≤ 0 := by
    refine h.trans ?_
    have i4 : rayP K x * (s * (s - l) * (1 - s)) / 6 = s * (rayP K x / 3 * ((s - l) * (1 - s)) / 2) := by ring
    rw [i4]
    linarith
  rw [(hG s hs.le hs1).1] at hGs
  rw [← hA] at hGs ⊢
  rw [show M - (circR (α₀ + Δ * s) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at hGs
  linarith

end

end E99Hoop.Slim.W3
