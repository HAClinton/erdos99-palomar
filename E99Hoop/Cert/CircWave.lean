module

public import E99Hoop.Cert.CircSum
public import E99Hoop.Cert.CircNode

@[expose] public section

/-!
# One wave at one node: the two identities (push PAIRCERT, task H)

* `CWOK w r`: the numbers `w` of the kernel are those of the line `r` of the table (decided by the kernel, `cwR_ok`, `cwA_ok`);
* `wave_id`: `(Σ h_m u^m)(V - 1) = -4 sin 3β · g_k(β)`, up to the constants; `row_id`: the value where `sin 3β = 0`;
* `core`: from the size of the residue to the digit.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace E99Hoop.PairCert.CT

noncomputable section

/- ### The numbers of a wave -/

/-- `a + b·i` modulo `rM`. -/
def resi (z : ℤ × ℤ) : ℕ := ((z.1 + z.2 * (rX : ℤ)) % (rM : ℤ)).toNat

/-- The integers `h_m` over `2^21`: `m = -7, -5, …, 7`. -/
def hc (r : IntWave) (m : ℕ) : ℤ × ℤ :=
  let a : ℕ → ℤ × ℤ := fun j : ℕ => ((r.α.getD j (0, 0)).1 + (r.β.getD j (0, 0)).2, (r.α.getD j (0, 0)).2 - (r.β.getD j (0, 0)).1)
  let b : ℕ → ℤ × ℤ := fun j : ℕ => ((r.α.getD j (0, 0)).1 - (r.β.getD j (0, 0)).2, (r.α.getD j (0, 0)).2 + (r.β.getD j (0, 0)).1)
  match m with
  | 0 => (-(b 2).1, -(b 2).2)
  | 1 => ((b 2).1 - (b 1).1, (b 2).2 - (b 1).2)
  | 2 => ((b 1).1 - (b 0).1, (b 1).2 - (b 0).2)
  | 3 => (-6 * r.c.2 + (b 0).1, 6 * r.c.1 + (b 0).2)
  | 4 => (-6 * r.c.2 - (a 0).1, 6 * r.c.1 - (a 0).2)
  | 5 => ((a 0).1 - (a 1).1, (a 0).2 - (a 1).2)
  | 6 => ((a 1).1 - (a 2).1, (a 1).2 - (a 2).2)
  | _ => ((a 2).1, (a 2).2)

/-- `K₀²` -/
def K2 : ℕ := 506306251562500

def sc (z : ℤ × ℤ) : ℤ × ℤ := ((K2 : ℤ) * z.1, (K2 : ℤ) * z.2)
def zc (r : IntWave) (j : ℤ) : ℤ × ℤ := (r.c.1 * j, r.c.2 * j)
def l1 (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs

/-- The numbers of the kernel for the line `r`. -/
def CWOK (w : CW) (r : IntWave) : Prop :=
  (r.α.length = 3 ∧ r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 ∧ w.p ≤ 4 ∧ w.h ≤ 12 ∧ (w.p : ℤ) = r.p ∧ (w.h : ℤ) = 2 * r.q - r.p + 6) ∧
  (w.h0 = resi (sc (hc r 0)) ∧ w.h1 = resi (sc (hc r 1)) ∧ w.h2 = resi (sc (hc r 2)) ∧ w.h3 = resi (sc (hc r 3)) ∧
    w.h4 = resi (sc (hc r 4)) ∧ w.h5 = resi (sc (hc r 5)) ∧ w.h6 = resi (sc (hc r 6)) ∧ w.h7 = resi (sc (hc r 7))) ∧
  (w.ck = Sound.Bounds.KI r.p.natAbs * Sound.Bounds.KI r.q.natAbs ∧ 0 < w.ck ∧ w.ck ≤ 2 ^ 50 ∧
    K2 * (l1 (hc r 0) + l1 (hc r 1) + l1 (hc r 2) + l1 (hc r 3) + l1 (hc r 4) + l1 (hc r 5) + l1 (hc r 6) + l1 (hc r 7)) ≤ w.ck * 2 ^ 20) ∧
  (w.z0 = resi (sc (zc r (2 * r.q - r.p))) ∧ w.z1 = resi (sc (zc r (r.q - 2 * r.p))) ∧ w.z2 = resi (sc (zc r (-r.p - r.q))) ∧
    K2 * l1 (zc r (2 * r.q - r.p)) ≤ w.ck * 2 ^ 20 ∧ K2 * l1 (zc r (r.q - 2 * r.p)) ≤ w.ck * 2 ^ 20 ∧ K2 * l1 (zc r (-r.p - r.q)) ≤ w.ck * 2 ^ 20)

instance (w : CW) (r : IntWave) : Decidable (CWOK w r) := by unfold CWOK; infer_instance

/-- All numbers of a table. -/
def CWS (cws : List (List CW)) (T : List IntWave) : Prop :=
  cws.length = 5 ∧ ∀ p < 5, (cws.getD p []).length = ((groupsI T).getD p []).length ∧ ∀ i < ((groupsI T).getD p []).length,
    CWOK ((cws.getD p []).getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (((groupsI T).getD p []).getD i ⟨0, 0, (0, 0), [], []⟩)

instance (cws : List (List CW)) (T : List IntWave) : Decidable (CWS cws T) := by unfold CWS; infer_instance

theorem cwR_ok : CWS cwR tableR := by decide +kernel
theorem cwA_ok : CWS cwA tableA := by decide +kernel

attribute [local irreducible] rM rX rY

/-- A pair of integers as a complex number. -/
def zi (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem resi_cx (z : ℤ × ℤ) : Cx (resi z) (zi z) := by
  refine ⟨z.1, z.2, ?_, rfl⟩
  have hM : (rM : ℤ) ≠ 0 := by
    have : 0 < rM := lt_of_le_of_lt (Nat.zero_le _) rX_lt_rM
    exact_mod_cast this.ne'
  unfold resi
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM)]
  exact Int.mod_modEq _ _

theorem zi_sc (z : ℤ × ℤ) : zi (sc z) = (K2 : ℂ) * zi z := by
  unfold zi sc
  push_cast
  ring

theorem norm_zi (z : ℤ × ℤ) : ‖zi z‖ ≤ (l1 z : ℝ) := by
  unfold zi l1
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/- ### The identities -/

theorem coef20_zi (z : ℤ × ℤ) : coef20 z = zi z / 2 ^ 20 := by
  apply Complex.ext
  · have : (zi z / 2 ^ 20 : ℂ) = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by
      unfold zi; push_cast; ring
    rw [this]; simp [coef20]
  · have : (zi z / 2 ^ 20 : ℂ) = (((z.1 : ℝ) / 1048576 : ℝ) : ℂ) + (((z.2 : ℝ) / 1048576 : ℝ) : ℂ) * Complex.I := by
      unfold zi; push_cast; ring
    rw [this]; simp [coef20]

theorem inner_k_e (w : WaveCoef) (β : ℝ) : inner ℝ w.k (e β) = w.p * Real.cos β + (2 * w.q - w.p) / √3 * Real.sin β := by
  rw [inner_eq]
  rfl

theorem inner_k_Je (w : WaveCoef) (β : ℝ) : inner ℝ w.k (J (e β)) = -(w.p * Real.sin β) + (2 * w.q - w.p) / √3 * Real.cos β := by
  rw [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, mul_neg]
  rfl

/-- The product `b_|p| b_|q|`. -/
theorem kerB_ck {w : CW} {r : IntWave} (h : CWOK w r) : kerB r.p.natAbs * kerB r.q.natAbs = (w.ck : ℝ) / K2 := by
  rw [Sound.Bounds.kerB_KI h.1.2.1, Sound.Bounds.kerB_KI h.1.2.2.1, h.2.2.1.1]
  have : (K2 : ℝ) = (Sound.Bounds.KI 0 : ℝ) * Sound.Bounds.KI 0 := by norm_num [K2, Sound.Bounds.KI]
  rw [this]
  push_cast
  rw [div_mul_div_comm]

theorem gw_changed {w : CW} {r : IntWave} (h : CWOK w r) (β : ℝ) : (w.ck : ℂ) * gw (changed r.toCoef) β = (K2 : ℂ) * (r.toCoef.W (e β) * r.toCoef.E ((1 / 2 : ℝ) • e β)) := by
  have h1 := Sound.iteratedDeriv_wt_changed r.toCoef 0 β
  rw [iteratedDeriv_zero, iteratedDeriv_zero, show r.toCoef.p.natAbs = r.p.natAbs from rfl, show r.toCoef.q.natAbs = r.q.natAbs from rfl, kerB_ck h] at h1
  have h2 : (changed r.toCoef).W (e β) = r.toCoef.W (e β) / (((w.ck : ℝ) / K2 : ℝ) : ℂ) := h1
  have h3 : (changed r.toCoef).E ((1 / 2 : ℝ) • e β) = r.toCoef.E ((1 / 2 : ℝ) • e β) := rfl
  have h4 : (w.ck : ℂ) ≠ 0 := by exact_mod_cast h.2.2.1.2.1.ne'
  have h5 : (K2 : ℂ) ≠ 0 := by norm_num [K2]
  rw [gw, h2, h3]
  push_cast
  field_simp

/-- The polynomial in `x = exp(3iβ)`, `y = 1/x`. -/
theorem poly_id (x y c a1 a2 a3 b1 b2 b3 : ℂ) (h : x * y = 1) :
    -b3 * y ^ 7 + (b3 - b2) * y ^ 5 + (b2 - b1) * y ^ 3 + (c + b1) * y + (c - a1) * x + (a1 - a2) * x ^ 3 + (a2 - a3) * x ^ 5 + a3 * x ^ 7 =
      c * (x + y) + (x - y) * (a1 * x ^ 2 + b1 * y ^ 2 + (a2 * x ^ 4 + b2 * y ^ 4) + (a3 * x ^ 6 + b3 * y ^ 6)) := by
  linear_combination (a1 * x + a2 * x ^ 3 + a3 * x ^ 5 - b1 * y - b2 * y ^ 3 - b3 * y ^ 5) * h

theorem ex_pow (x : ℝ) (n : ℕ) : ex x ^ n = ex (x * n) := by
  rw [ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `V = exp(2πi⟨k, e β⟩)` -/
def Vk (r : IntWave) (β : ℝ) : ℂ := ex (2 * π * Real.cos β * r.p) * ex (2 * π / √3 * Real.sin β * (2 * r.q - r.p))

/-- `Σ h_m u^m`, times `K₀²·2^21`. -/
def Sk (r : IntWave) (β : ℝ) : ℂ :=
  zi (sc (hc r 0)) * ex (3 * β * (-7)) + zi (sc (hc r 1)) * ex (3 * β * (-5)) + zi (sc (hc r 2)) * ex (3 * β * (-3)) + zi (sc (hc r 3)) * ex (3 * β * (-1)) +
    zi (sc (hc r 4)) * ex (3 * β * 1) + zi (sc (hc r 5)) * ex (3 * β * 3) + zi (sc (hc r 6)) * ex (3 * β * 5) + zi (sc (hc r 7)) * ex (3 * β * 7)

/-- **The identity at a node.** -/
theorem wave_id {w : CW} {r : IntWave} (h : CWOK w r) {β : ℝ} (hs : Real.sin (3 * β) ≠ 0) :
    Sk r β / 2 ^ 21 * (Vk r β - 1) = -((4 * Real.sin (3 * β) : ℝ) : ℂ) * ((w.ck : ℂ) * gw (changed r.toCoef) β) := by
  rw [gw_changed h, WaveCoef.W_e _ hs, WaveCoef.E_half]
  set θ : ℝ := π * inner ℝ r.toCoef.k (e β) with hθ
  -- the wave
  have hV : Vk r β = ex θ * ex θ := by
    unfold Vk
    rw [ex_mul, ex_mul, hθ, inner_k_e, show (r.toCoef.p : ℝ) = r.p from rfl, show (r.toCoef.q : ℝ) = r.q from rfl]
    congr 1
    ring
  have hE : ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I = ex θ := (ex_parts θ).symm
  have hV2 : ex θ * ex θ - 1 = 2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) * ex θ := by
    have e1 : ex θ * ex (-θ) = 1 := by rw [ex_mul, add_neg_cancel, ex_zero]
    have e2 : ((Real.sin θ : ℝ) : ℂ) * (2 * Complex.I) = ex θ - ex (-θ) := by
      rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    linear_combination (-ex θ) * e2 + e1
  -- the polynomial
  have hxy : ex (3 * β) * ex (-(3 * β)) = 1 := by rw [ex_mul, add_neg_cancel, ex_zero]
  have hc3 : ((Real.cos (3 * β) : ℝ) : ℂ) * 2 = ex (3 * β) + ex (-(3 * β)) := by
    rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hs3 : ((Real.sin (3 * β) : ℝ) : ℂ) * (2 * Complex.I) = ex (3 * β) - ex (-(3 * β)) := by
    rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hI := Complex.I_mul_I
  have cs : ∀ n : ℕ, ((Real.cos ((6 * (n + 1) : ℕ) * β) : ℝ) : ℂ) * 2 = ex (3 * β) ^ (2 * (n + 1)) + ex (-(3 * β)) ^ (2 * (n + 1)) ∧
      ((Real.sin ((6 * (n + 1) : ℕ) * β) : ℝ) : ℂ) * 2 = -Complex.I * (ex (3 * β) ^ (2 * (n + 1)) - ex (-(3 * β)) ^ (2 * (n + 1))) := by
    intro n
    have e1 : 3 * β * ((2 * (n + 1) : ℕ) : ℝ) = (6 * (n + 1) : ℕ) * β := by push_cast; ring
    have e2 : -(3 * β) * ((2 * (n + 1) : ℕ) : ℝ) = -((6 * (n + 1) : ℕ) * β) := by push_cast; ring
    rw [ex_pow, ex_pow, e1, e2, ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
    constructor
    · push_cast; ring
    · push_cast
      linear_combination (2 * Complex.sin (6 * (n + 1) * β)) * hI
  have hsC : ((Real.sin (3 * β) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hκ : ((Real.sin (3 * β) : ℝ) : ℂ) * r.toCoef.kappa β = 3 * coef20 r.c * ((Real.cos (3 * β) : ℝ) : ℂ) + ((Real.sin (3 * β) : ℝ) : ℂ) *
      ((coef20 (r.α.getD 0 (0, 0)) * ((Real.cos ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 0 (0, 0)) * ((Real.sin ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ)) +
        (coef20 (r.α.getD 1 (0, 0)) * ((Real.cos ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 1 (0, 0)) * ((Real.sin ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ)) +
        (coef20 (r.α.getD 2 (0, 0)) * ((Real.cos ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) + coef20 (r.β.getD 2 (0, 0)) * ((Real.sin ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ))) := by
    unfold WaveCoef.kappa cot3
    rw [show r.toCoef.deg = 3 from h.1.1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add]
    congr 1
    rw [show r.toCoef.c = coef20 r.c from rfl, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp
    push_cast
    ring
  have p : ∀ n : ℕ, ex (3 * β * n) = ex (3 * β) ^ n ∧ ex (3 * β * (-(n : ℝ))) = ex (-(3 * β)) ^ n := fun n =>
    ⟨(ex_pow _ _).symm, by rw [ex_pow]; congr 1; ring⟩
  have hS : Sk r β = (K2 : ℂ) * (zi (hc r 0) * ex (-(3 * β)) ^ 7 + zi (hc r 1) * ex (-(3 * β)) ^ 5 + zi (hc r 2) * ex (-(3 * β)) ^ 3 + zi (hc r 3) * ex (-(3 * β)) +
      zi (hc r 4) * ex (3 * β) + zi (hc r 5) * ex (3 * β) ^ 3 + zi (hc r 6) * ex (3 * β) ^ 5 + zi (hc r 7) * ex (3 * β) ^ 7) := by
    have p7 := p 7
    have p5 := p 5
    have p3 := p 3
    push_cast at p7 p5 p3
    unfold Sk
    rw [p7.1, p7.2, p5.1, p5.2, p3.1, p3.2, show 3 * β * (-1) = -(3 * β) by ring, mul_one]
    simp only [zi_sc]
    ring
  -- the coefficients
  set A : ℕ → ℂ := fun j => zi (r.α.getD j (0, 0)) - Complex.I * zi (r.β.getD j (0, 0)) with hA
  set B : ℕ → ℂ := fun j => zi (r.α.getD j (0, 0)) + Complex.I * zi (r.β.getD j (0, 0)) with hB
  have q0 : zi (hc r 0) = -B 2 := by simp only [hc, zi, hB]; push_cast; linear_combination (-((r.β.getD 2 (0, 0)).2 : ℂ)) * hI * (-1)
  have q1 : zi (hc r 1) = B 2 - B 1 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (((r.β.getD 1 (0, 0)).2 : ℂ) - ((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  have q2 : zi (hc r 2) = B 1 - B 0 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (((r.β.getD 0 (0, 0)).2 : ℂ) - ((r.β.getD 1 (0, 0)).2 : ℂ)) * hI
  have q3 : zi (hc r 3) = 6 * Complex.I * zi r.c + B 0 := by
    simp only [hc, zi, hB]; push_cast; linear_combination (-((r.β.getD 0 (0, 0)).2 : ℂ) - 6 * (r.c.2 : ℂ)) * hI
  have q4 : zi (hc r 4) = 6 * Complex.I * zi r.c - A 0 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (-((r.β.getD 0 (0, 0)).2 : ℂ) - 6 * (r.c.2 : ℂ)) * hI
  have q5 : zi (hc r 5) = A 0 - A 1 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 0 (0, 0)).2 : ℂ) - ((r.β.getD 1 (0, 0)).2 : ℂ)) * hI
  have q6 : zi (hc r 6) = A 1 - A 2 := by
    simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 1 (0, 0)).2 : ℂ) - ((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  have q7 : zi (hc r 7) = A 2 := by simp only [hc, zi, hA]; push_cast; linear_combination (((r.β.getD 2 (0, 0)).2 : ℂ)) * hI
  rw [q0, q1, q2, q3, q4, q5, q6, q7, poly_id _ _ _ _ _ _ _ _ _ hxy] at hS
  have c0 := cs 0
  have c1 := cs 1
  have c2 := cs 2
  simp only [show 2 * (0 + 1) = 2 from rfl, show 2 * (1 + 1) = 4 from rfl, show 2 * (2 + 1) = 6 from rfl] at c0 c1 c2
  have hfin : Sk r β = (K2 : ℂ) * (2 ^ 21 * (2 * Complex.I) * (((Real.sin (3 * β) : ℝ) : ℂ) * r.toCoef.kappa β)) := by
    rw [hS, hκ]
    simp only [coef20_zi]
    rw [← hs3, ← hc3]
    generalize ((Real.cos ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) = C0 at *
    generalize ((Real.cos ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) = C1 at *
    generalize ((Real.cos ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) = C2 at *
    generalize ((Real.sin ((6 * (0 + 1) : ℕ) * β) : ℝ) : ℂ) = S0 at *
    generalize ((Real.sin ((6 * (1 + 1) : ℕ) * β) : ℝ) : ℂ) = S1 at *
    generalize ((Real.sin ((6 * (2 + 1) : ℕ) * β) : ℝ) : ℂ) = S2 at *
    simp only [hA, hB]
    generalize ex (3 * β) = x at *
    generalize ex (-(3 * β)) = y at *
    generalize ((Real.sin (3 * β) : ℝ) : ℂ) = s at *
    have k0 : (zi (r.α.getD 0 (0, 0)) - Complex.I * zi (r.β.getD 0 (0, 0))) * x ^ 2 + (zi (r.α.getD 0 (0, 0)) + Complex.I * zi (r.β.getD 0 (0, 0))) * y ^ 2 =
        2 * (zi (r.α.getD 0 (0, 0)) * C0 + zi (r.β.getD 0 (0, 0)) * S0) := by
      linear_combination (-zi (r.α.getD 0 (0, 0))) * c0.1 - zi (r.β.getD 0 (0, 0)) * c0.2
    have k1 : (zi (r.α.getD 1 (0, 0)) - Complex.I * zi (r.β.getD 1 (0, 0))) * x ^ 4 + (zi (r.α.getD 1 (0, 0)) + Complex.I * zi (r.β.getD 1 (0, 0))) * y ^ 4 =
        2 * (zi (r.α.getD 1 (0, 0)) * C1 + zi (r.β.getD 1 (0, 0)) * S1) := by
      linear_combination (-zi (r.α.getD 1 (0, 0))) * c1.1 - zi (r.β.getD 1 (0, 0)) * c1.2
    have k2 : (zi (r.α.getD 2 (0, 0)) - Complex.I * zi (r.β.getD 2 (0, 0))) * x ^ 6 + (zi (r.α.getD 2 (0, 0)) + Complex.I * zi (r.β.getD 2 (0, 0))) * y ^ 6 =
        2 * (zi (r.α.getD 2 (0, 0)) * C2 + zi (r.β.getD 2 (0, 0)) * S2) := by
      linear_combination (-zi (r.α.getD 2 (0, 0))) * c2.1 - zi (r.β.getD 2 (0, 0)) * c2.2
    rw [k0, k1, k2]
    ring
  rw [hfin, hV, hV2, hE]
  push_cast
  linear_combination (8 * (K2 : ℂ) * Complex.sin (3 * β) * r.toCoef.kappa β * Complex.sin θ * ex θ) * hI * (1 / 2)

/-- The number `j` at the direction `60°·a` and its sign. -/
def ja (r : IntWave) (a : ℕ) : ℤ := match a % 3 with
  | 0 => 2 * r.q - r.p
  | 1 => r.q - 2 * r.p
  | _ => -r.p - r.q

/-- **The value on the rows.** -/
theorem row_id {w : CW} {r : IntWave} (h : CWOK w r) {a : ℕ} (ha : a < 6) :
    (w.ck : ℂ) * gw (changed r.toCoef) (π / 3 * a) = (if 3 ≤ a then -1 else 1) * (zi (sc (zc r (ja r a))) / 2 ^ 20 * ((π * √3 / 3 : ℝ) : ℂ)) := by
  have hs : Real.sin (3 * (π / 3 * a)) = 0 := by
    rw [show 3 * (π / 3 * (a : ℝ)) = (a : ℕ) * π by ring]
    exact Real.sin_nat_mul_pi a
  have hθ : Real.sin (π * inner ℝ r.toCoef.k (e (π / 3 * a))) = 0 := sin_pi_inner_row r.toCoef.k_mem hs
  have hsq := Real.sin_sq_add_cos_sq (π * inner ℝ r.toCoef.k (e (π / 3 * a)))
  rw [gw_changed h, WaveCoef.W_row _ hs, WaveCoef.E_half, hθ]
  rw [hθ] at hsq
  have hcc : ((Real.cos (π * inner ℝ r.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) * ((Real.cos (π * inner ℝ r.toCoef.k (e (π / 3 * a))) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    norm_cast
    nlinarith
  have hJ : inner ℝ r.toCoef.k (J (e (π / 3 * a))) = (if 3 ≤ a then -1 else 1) * ((ja r a : ℝ) * (√3 / 3)) := by
    rw [inner_k_Je, show (r.toCoef.p : ℝ) = r.p from rfl, show (r.toCoef.q : ℝ) = r.q from rfl]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : √3 ≠ 0 := by positivity
    have hd : ∀ x : ℝ, x / √3 = x * (√3 / 3) := fun x => by
      rw [div_eq_iff h0]
      linear_combination (-x / 3) * h3
    rw [hd]
    have t1 : Real.cos (π / 3 * 2) = -(1 / 2) := by rw [show π / 3 * 2 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have t2 : Real.sin (π / 3 * 2) = √3 / 2 := by rw [show π / 3 * 2 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    interval_cases a
    · simp [ja]
    · simp [ja, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    · simp only [Nat.cast_ofNat, t1, t2]
      simp [ja]
      ring
    · have e : π / 3 * ((3 : ℕ) : ℝ) = π := by push_cast; ring
      rw [e, Real.cos_pi, Real.sin_pi]
      simp [ja]
    · have e : π / 3 * ((4 : ℕ) : ℝ) = π / 3 + π := by push_cast; ring
      rw [e, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      simp [ja]
      ring
    · have e : π / 3 * ((5 : ℕ) : ℝ) = π / 3 * 2 + π := by push_cast; ring
      rw [e, Real.cos_add_pi, Real.sin_add_pi, t1, t2]
      simp [ja]
      ring
  rw [hJ, show r.toCoef.c = coef20 r.c from rfl, coef20_zi, zi_sc]
  have hz : zi (zc r (ja r a)) = zi r.c * ((ja r a : ℤ) : ℂ) := by unfold zi zc; push_cast; ring
  rw [hz]
  push_cast at hcc ⊢
  generalize Complex.cos (π * ((inner ℝ r.toCoef.k (e (π / 3 * a)) : ℝ) : ℂ)) = X at *
  split
  · push_cast
    linear_combination (-(K2 : ℂ) * (zi r.c / 2 ^ 20) * π * (ja r a : ℂ) * ((√3 : ℝ) : ℂ) / 3) * hcc
  · push_cast
    linear_combination ((K2 : ℂ) * (zi r.c / 2 ^ 20) * π * (ja r a : ℂ) * ((√3 : ℝ) : ℂ) / 3) * hcc

/- ### From the residue to the digit -/

/-- `S (V - 1) + W c D` small means `D` near `G`. -/
theorem core {S S0 V V0 W D G : ℂ} {s c η T : ℝ} (hc : 0 < c) (hS0 : ‖S0‖ ≤ c / 2) (hS : ‖S - S0‖ ≤ c * (10000 * u100)) (hV0 : ‖V0‖ ≤ 1)
    (hV : ‖V - V0‖ ≤ 300000 * u100) (hW : ‖W - ((4 * s : ℝ) : ℂ)‖ ≤ 9000 * u100) (hG : ‖G‖ ≤ 3 / 10)
    (hid : S0 * (V0 - 1) = -((4 * s : ℝ) : ℂ) * ((c : ℂ) * G)) (hs : 1 / 2 ^ 14 ≤ |s|) (hη0 : 1 / 2 ^ 62 ≤ η) (hη1 : η ≤ 1) (hT : T ≤ 3 * |s| + 4000 * u100)
    (h1 : |(S * (V - 1) + W * ((c : ℂ) * D)).re| ≤ c * T * η) (h2 : |(S * (V - 1) + W * ((c : ℂ) * D)).im| ≤ c * T * η) :
    |(D - G).re| ≤ η ∧ |(D - G).im| ≤ η := by
  have hu := u100_pos
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hη0
  set R := S * (V - 1) + W * ((c : ℂ) * D) with hR
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hE : R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G)) = (S - S0) * (V - 1) + S0 * (V - V0) + (W - ((4 * s : ℝ) : ℂ)) * ((c : ℂ) * D) := by
    rw [hR]
    linear_combination hid
  have hsm : 300000 * u100 ≤ 1 := by unfold u100; norm_num
  have hV1 : ‖V - 1‖ ≤ 3 := by
    have : V - 1 = (V - V0) + V0 - 1 := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (V - V0) V0
    rw [norm_one]
    linarith
  have e1 : ‖(S - S0) * (V - 1)‖ ≤ c * (30000 * u100) := by
    rw [norm_mul]
    calc _ ≤ c * (10000 * u100) * 3 := mul_le_mul hS hV1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : ‖S0 * (V - V0)‖ ≤ c * (150000 * u100) := by
    rw [norm_mul]
    calc _ ≤ c / 2 * (300000 * u100) := mul_le_mul hS0 hV (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e3 : ‖(W - ((4 * s : ℝ) : ℂ)) * ((c : ℂ) * D)‖ ≤ c * (9000 * u100 * ‖D‖) := by
    rw [norm_mul, norm_mul, hcn]
    calc _ ≤ 9000 * u100 * (c * ‖D‖) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ = _ := by ring
  have hEn : ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ c * (180000 * u100 + 9000 * u100 * ‖D‖) := by
    rw [hE]
    refine norm_add₃_le.trans ?_
    linarith
  -- a first bound of `D`
  have hR2 : ‖R‖ ≤ 2 * (c * T * η) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    linarith
  have hn4 : ‖((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ = c * (4 * |s| * ‖D - G‖) := by
    rw [norm_mul, norm_mul, hcn, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have hs0 : 0 < |s| := lt_of_lt_of_le (by positivity) hs
  have hT0 : T * η ≤ 3 * |s| + 4000 * u100 := by
    have hp : 0 ≤ 3 * |s| + 4000 * u100 := by positivity
    calc T * η ≤ (3 * |s| + 4000 * u100) * η := mul_le_mul_of_nonneg_right hT hη.le
      _ ≤ (3 * |s| + 4000 * u100) * 1 := mul_le_mul_of_nonneg_left hη1 hp
      _ = _ := mul_one _
  have hDn : ‖D‖ ≤ ‖D - G‖ + 3 / 10 := by
    have : D = (D - G) + G := by ring
    calc ‖D‖ = ‖(D - G) + G‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hx : 4 * |s| * ‖D - G‖ ≤ 2 * (T * η) + (180000 * u100 + 9000 * u100 * ‖D‖) := by
    have h5 : ‖((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ ‖R‖ + ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ := by
      have := norm_sub_le R (R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G)))
      rwa [sub_sub_cancel] at this
    rw [hn4] at h5
    refine le_of_mul_le_mul_left (a := c) ?_ hc
    linarith
  have hus : 1000000 * u100 ≤ |s| := le_trans (by unfold u100; norm_num) hs
  have hx2 : ‖D - G‖ ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have h6 : 9000 * u100 * ‖D‖ ≤ 9000 * u100 * (‖D - G‖ + 3 / 10) := mul_le_mul_of_nonneg_left hDn (by positivity)
    have h7 : 1000000 * u100 * ‖D - G‖ ≤ |s| * ‖D - G‖ := mul_le_mul_of_nonneg_right hus (norm_nonneg _)
    have h8 : |s| * 2 ≤ |s| * ‖D - G‖ := mul_le_mul_of_nonneg_left hcon.le hs0.le
    have h9 : u100 * 2 ≤ u100 * ‖D - G‖ := mul_le_mul_of_nonneg_left hcon.le hu.le
    linarith
  have hD3 : ‖D‖ ≤ 23 / 10 := by linarith
  have hEn2 : ‖R - ((4 * s : ℝ) : ℂ) * ((c : ℂ) * (D - G))‖ ≤ c * (201000 * u100) := by
    refine hEn.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    have := mul_le_mul_of_nonneg_left hD3 (by positivity : 0 ≤ 9000 * u100)
    linarith
  have hslack : 3 * |s| * η + 4000 * u100 * η + 201000 * u100 ≤ 4 * |s| * η := by
    have k1 : 1 / 2 ^ 14 * (1 / 2 ^ 62) ≤ |s| * η := mul_le_mul hs hη0 (by positivity) (abs_nonneg _)
    have k2 : 4000 * u100 * η ≤ 4000 * u100 * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
    have k3 : 205000 * u100 ≤ 1 / 2 ^ 14 * (1 / 2 ^ 62) := by unfold u100; norm_num
    linarith
  have hTη : T * η ≤ 3 * |s| * η + 4000 * u100 * η := by
    calc T * η ≤ (3 * |s| + 4000 * u100) * η := mul_le_mul_of_nonneg_right hT hη.le
      _ = _ := by ring
  have part : ∀ a b : ℝ, |a| ≤ c * T * η → |a - 4 * s * (c * b)| ≤ c * (201000 * u100) → |b| ≤ η := by
    intro a b ha hb
    have h5 : |4 * s * (c * b)| ≤ |a| + |a - 4 * s * (c * b)| := by
      have := abs_sub a (a - 4 * s * (c * b))
      rwa [sub_sub_cancel] at this
    have h6 : |4 * s * (c * b)| = c * (4 * |s| * |b|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    rw [h6] at h5
    have h7 : 4 * |s| * |b| ≤ T * η + 201000 * u100 := by
      refine le_of_mul_le_mul_left (a := c) ?_ hc
      linarith
    refine le_of_mul_le_mul_left (a := 4 * |s|) ?_ (by positivity)
    linarith
  constructor
  · refine part R.re _ h1 ?_
    have := (Complex.abs_re_le_norm _).trans hEn2
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
    exact this
  · refine part R.im _ h2 ?_
    have := (Complex.abs_im_le_norm _).trans hEn2
    rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at this
    exact this

end

end E99Hoop.PairCert.CT
