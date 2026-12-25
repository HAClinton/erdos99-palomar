module

public import E99Hoop.Sound.BoundsNode

@[expose] public section

/-!
# The five numbers of a wave are right (push HSOUND, helper BOUNDS)

`sinJ_ap`, `polJ_ap`, `partJ_ap`: the integers of `BoundsEval.lean` follow the closed forms of `BoundsForm.lean`, with errors that are the same
at every node; `waveJ_le`: `‖w_k^(j)(t)‖·2^40` is at most the `j`-th number of `waveJ`.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

variable {w : WaveCoef} {t : ℝ}

/-- The error and size of the derivatives of `sinP`. -/
structure SinAp (w : WaveCoef) (t : ℝ) (S : SJ) : Prop where
  h0 : Ap (Sd w 0 t) S.s0 (2 ^ 20) 1
  h1 : Ap (Sd w 1 t) S.s1 (2 ^ 24) 13
  h2 : Ap (Sd w 2 t) S.s2 (2 ^ 28) 182
  h3 : Ap (Sd w 3 t) S.s3 (2 ^ 32) 2717
  h4 : Ap (Sd w 4 t) S.s4 (2 ^ 36) 42939

theorem sinJ_ap {f a c s : ℤ} (hf : Ap (ph w t) f 105304 13) (ha : Ap (ph1 w t) a 105304 13) (hc : Ap (cosP w t) c (2 ^ 20) 1)
    (hs : Ap (sinP w t) s (2 ^ 20) 1) : SinAp w t (sinJ f a c s) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := sinP_forms w t
  have a2 := (ha.mul ha).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have f2 := (hf.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have af := (ha.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have k1 := (ha.mul hc).weaken' (2 ^ 24) 13 (by norm_num) (by norm_num)
  have k2 := (((a2.mul hs).add (hf.mul hc)).neg).weaken' (2 ^ 28) 182 (by norm_num) (by norm_num)
  have k3 := (((af.mul hs).imul 3 3 (by norm_num)).sub (((a2.mul ha).add ha).mul hc)).weaken' (2 ^ 32) 2717 (by norm_num) (by norm_num)
  have k4 := (((((a2.mul a2).add (a2.imul 4 4 (by norm_num))).sub (f2.imul 3 3 (by norm_num))).mul hs).add
    ((((a2.mul hf).imul 6 6 (by norm_num)).add hf).mul hc)).weaken' (2 ^ 36) 42939 (by norm_num) (by norm_num)
  refine ⟨hs.congr e0.symm, k1.congr e1.symm, k2.congr e2.symm, k3.congr ?_, k4.congr ?_⟩
  · rw [e3]; push_cast; ring
  · rw [e4]; push_cast; ring

/-- The error and size of the derivatives of `polP`. -/
structure PolAp (w : WaveCoef) (t : ℝ) (P : SJ) : Prop where
  h0 : Ap (Pd w 0 t) P.s0 (2 ^ 31) 20
  h1 : Ap (Pd w 1 t) P.s1 (2 ^ 42) 196
  h2 : Ap (Pd w 2 t) P.s2 (31601 * 2 ^ 38) 3050
  h3 : Ap (Pd w 3 t) P.s3 (113800001 * 2 ^ 38) 58640
  h4 : Ap (Pd w 4 t) P.s4 (546280000010 * 2 ^ 38) 1332300

/-- A priori sizes of the derivatives of `polP`. -/
structure PolSize (w : WaveCoef) (t : ℝ) : Prop where
  h0 : |Pd w 0 t| ≤ ((20 : ℕ) : ℝ)
  h1 : |Pd w 1 t| ≤ ((196 : ℕ) : ℝ)
  h2 : |Pd w 2 t| ≤ ((3050 : ℕ) : ℝ)
  h3 : |Pd w 3 t| ≤ ((58640 : ℕ) : ℝ)
  h4 : |Pd w 4 t| ≤ ((1332300 : ℕ) : ℝ)

theorem polJ_ap {c s : ℤ} {S : SJ} (hS : SinAp w t S) (hP : PolSize w t) (hc : Ap (Real.cos (3 * t)) c 2118 1) (hs : Ap (Real.sin (3 * t)) s 2118 1)
    (hs0 : 3022314549036572936766 ≤ s.natAbs) : PolAp w t (polJ c s S) := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := polP_forms w t _ _ rfl rfl _ _ _ _ _ rfl rfl rfl rfl rfl
  have C0 := hc.mul hS.h0
  have C1 := hc.mul hS.h1
  have C2 := hc.mul hS.h2
  have C3 := hc.mul hS.h3
  have C4 := hc.mul hS.h4
  have D0 := hs.mul hS.h0
  have D1 := hs.mul hS.h1
  have D2 := hs.mul hS.h2
  have D3 := hs.mul hS.h3
  have N0 := (C0.imul 3 3 (by norm_num)).weaken' (2 ^ 22) 3 (by norm_num) (by norm_num)
  have P0 := (N0.div hs (q0.trans (by push_cast; ring)) hs0 20 hP.h0).weaken' (2 ^ 31) 20 (by norm_num) le_rfl
  have G0 := hc.mul P0
  have N1 := (((C1.sub (D0.imul 3 3 (by norm_num))).imul 3 3 (by norm_num)).sub (G0.imul 3 3 (by norm_num))).weaken' (2 ^ 33) 108
    (by norm_num) (by norm_num)
  have P1 := (N1.div hs (q1.trans (by push_cast; ring)) hs0 196 hP.h1).weaken' (13 * 2 ^ 38) 196 (by norm_num) le_rfl
  have G1 := hc.mul P1
  have N2 := ((((C2.sub (D1.imul 6 6 (by norm_num))).sub (C0.imul 9 9 (by norm_num))).imul 3 3 (by norm_num)).sub
    ((G1.imul 6 6 (by norm_num)).sub (N0.imul 9 9 (by norm_num)))).weaken' (79 * 2 ^ 38) 2010 (by norm_num) (by norm_num)
  have P2 := (N2.div hs (q2.trans (by push_cast; ring)) hs0 3050 hP.h2).weaken' (31601 * 2 ^ 38) 3050 (by norm_num) le_rfl
  have N3 := (((((C3.sub (D2.imul 9 9 (by norm_num))).sub (C1.imul 27 27 (by norm_num))).add (D0.imul 27 27 (by norm_num))).imul 3 3
    (by norm_num)).sub ((((hc.mul P2).imul 9 9 (by norm_num)).sub (N1.imul 27 27 (by norm_num))).sub (G0.imul 27 27 (by norm_num)))).weaken'
    (284500 * 2 ^ 38) 100000 (by norm_num) (by norm_num)
  have P3 := (N3.div hs (q3.trans (by push_cast; ring)) hs0 58640 hP.h3).weaken' (113800001 * 2 ^ 38) 58640 (by norm_num) le_rfl
  have N4 := ((((((C4.sub (D3.imul 12 12 (by norm_num))).sub (C2.imul 54 54 (by norm_num))).add (D1.imul 108 108 (by norm_num))).add
    (C0.imul 81 81 (by norm_num))).imul 3 3 (by norm_num)).sub ((((((hc.mul P3).imul 12 12 (by norm_num)).sub
    (N2.imul 54 54 (by norm_num))).sub (G1.imul 108 108 (by norm_num))).add (N0.imul 81 81 (by norm_num))))).weaken'
    (1365700000 * 2 ^ 38) 1500000 (by norm_num) (by norm_num)
  have P4 := (N4.div hs (q4.trans (by push_cast; ring)) hs0 1332300 hP.h4).weaken' (546280000010 * 2 ^ 38) 1332300 (by norm_num) le_rfl
  exact ⟨P0, P1.weaken' _ _ (by norm_num) le_rfl, P2, P3, P4⟩

/-- `X`, `Y` of one frequency. -/
theorem XY_ap {n : ℝ} {z : CI} {a b : ℤ} (hz : CS (n * t) z 84798) (ha : |a| ≤ ((32768 : ℕ) : ℤ)) (hb : |b| ≤ ((32768 : ℕ) : ℤ)) :
    Ap (Xr n a b t) (a * z.re + b * z.im) (2 ^ 33) 65536 ∧ Ap (Yr n a b t) (b * z.re - a * z.im) (2 ^ 33) 65536 :=
  ⟨((hz.1.imul a 32768 ha).add (hz.2.imul b 32768 hb)).weaken' _ _ (by norm_num) (by norm_num),
    ((hz.1.imul b 32768 hb).sub (hz.2.imul a 32768 ha)).weaken' _ _ (by norm_num) (by norm_num)⟩

theorem partJ_ap {N : Node} (hN : NodeAp N t) {S P : SJ} (hS : SinAp w t S) (hP : PolAp w t P) {c a1 a2 a3 b1 b2 b3 : ℤ}
    (hc : |c| ≤ ((32768 : ℕ) : ℤ)) (h1 : |a1| ≤ ((32768 : ℕ) : ℤ)) (h2 : |a2| ≤ ((32768 : ℕ) : ℤ)) (h3 : |a3| ≤ ((32768 : ℕ) : ℤ))
    (k1 : |b1| ≤ ((32768 : ℕ) : ℤ)) (k2 : |b2| ≤ ((32768 : ℕ) : ℤ)) (k3 : |b3| ≤ ((32768 : ℕ) : ℤ)) :
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 0) (partJ N S P c a1 a2 a3 b1 b2 b3).s0 (2 ^ 61) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 1) (partJ N S P c a1 a2 a3 b1 b2 b3).s1 (2 ^ 61) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 2) (partJ N S P c a1 a2 a3 b1 b2 b3).s2 (511 * 2 ^ 60) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 3) (partJ N S P c a1 a2 a3 b1 b2 b3).s3 (2097151 * 2 ^ 60) A) ∧
    (∃ A : ℕ, Ap (Vr w c a1 a2 a3 b1 b2 b3 t 4) (partJ N S P c a1 a2 a3 b1 b2 b3).s4 (8589934591 * 2 ^ 60) A) := by
  obtain ⟨X1, Y1⟩ := XY_ap (hN.z6.weaken 84798 (by norm_num)) h1 k1
  obtain ⟨X2, Y2⟩ := XY_ap (hN.z12.weaken 84798 (by norm_num)) h2 k2
  obtain ⟨X3, Y3⟩ := XY_ap hN.z18 h3 k3
  have T0 := ((X1.add X2).add X3).weaken' (2 ^ 35) 196608 (by norm_num) (by norm_num)
  have T1 := (((Y1.imul 6 6 (by norm_num)).add (Y2.imul 12 12 (by norm_num))).add (Y3.imul 18 18 (by norm_num))).weaken' (2 ^ 39) 2359296
    (by norm_num) (by norm_num)
  have T2 := ((((X1.imul 36 36 (by norm_num)).add (X2.imul 144 144 (by norm_num))).add (X3.imul 324 324 (by norm_num))).neg).weaken' (2 ^ 42)
    33030144 (by norm_num) (by norm_num)
  have T3 := ((((Y1.imul 216 216 (by norm_num)).add (Y2.imul 1728 1728 (by norm_num))).add (Y3.imul 5832 5832 (by norm_num))).neg).weaken'
    (2 ^ 46) 509607936 (by norm_num) (by norm_num)
  have T4 := (((X1.imul 1296 1296 (by norm_num)).add (X2.imul 20736 20736 (by norm_num))).add (X3.imul 104976 104976 (by norm_num))).weaken'
    (2 ^ 50) 8323596288 (by norm_num) (by norm_num)
  obtain ⟨S0, S1, S2, S3, S4⟩ := hS
  obtain ⟨P0, P1, P2, P3, P4⟩ := hP
  refine ⟨⟨_, Ap.congr (((P0.imul c 32768 hc).add (T0.mul S0)).weaken' (2 ^ 61) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr ((((P1.imul c 32768 hc).add (T1.mul S0)).add (T0.mul S1)).weaken' (2 ^ 61) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr (((((P2.imul c 32768 hc).add (T2.mul S0)).add ((T1.mul S1).imul 2 2 (by norm_num))).add (T0.mul S2)).weaken' (511 * 2 ^ 60) _
      (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr ((((((P3.imul c 32768 hc).add (T3.mul S0)).add ((T2.mul S1).imul 3 3 (by norm_num))).add ((T1.mul S2).imul 3 3 (by norm_num))).add
      (T0.mul S3)).weaken' (2097151 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩,
    ⟨_, Ap.congr (((((((P4.imul c 32768 hc).add (T4.mul S0)).add ((T3.mul S1).imul 4 4 (by norm_num))).add ((T2.mul S2).imul 6 6 (by norm_num))).add
      ((T1.mul S3).imul 4 4 (by norm_num))).add (T0.mul S4)).weaken' (8589934591 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩⟩
  all_goals first
    | (simp only [Vr]; done)
    | (simp only [Vr]; push_cast; ring)

/-- What is asked of a line of a table; all of it is decided by the kernel. -/
def RowOK (r : IntWave) : Prop :=
  r.α.length = 3 ∧ r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 ∧ r.p * r.p - r.p * r.q + r.q * r.q ≤ 12 ∧ |2 * r.q - r.p| ≤ 12 ∧
    |r.c.1| ≤ 32768 ∧ |r.c.2| ≤ 32768 ∧
    (∀ i ∈ [0, 1, 2], |(r.α.getD i (0, 0)).1| ≤ 32768 ∧ |(r.α.getD i (0, 0)).2| ≤ 32768 ∧ |(r.β.getD i (0, 0)).1| ≤ 32768 ∧
      |(r.β.getD i (0, 0)).2| ≤ 32768)

instance (r : IntWave) : Decidable (RowOK r) := by unfold RowOK; infer_instance

theorem norm_k_sq (w : WaveCoef) : ‖w.k‖ ^ 2 = 4 * ((w.p * w.p - w.p * w.q + w.q * w.q : ℤ) : ℝ) / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : w.k 0 = w.p := rfl
  have e2 : w.k 1 = (2 * w.q - w.p) / √3 := rfl
  rw [norm_sq_eq, e1, e2, div_pow, h3]
  push_cast
  ring

theorem RowOK.norm_k {r : IntWave} (h : RowOK r) : π * ‖r.toCoef.k‖ ≤ 13 := by
  have h1 := norm_k_sq r.toCoef
  have h2 : ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) ≤ 12 := by exact_mod_cast h.2.2.2.1
  have h3 : ‖r.toCoef.k‖ ≤ 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [h1]
    linarith
  have h4 := Real.pi_lt_d2
  have h5 := norm_nonneg r.toCoef.k
  nlinarith [Real.pi_pos]

/-- The number for the order `j` as a bound. -/
theorem part_le {r : IntWave} (h3 : r.α.length = 3) (j : ℕ) (hj : j ≤ 4) {X Y : ℤ} {ρ A B δ : ℕ}
    (hX : Ap (Vr r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t j) X ρ A)
    (hY : Ap (Vr r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t j) Y ρ B) (hδ : ρ + 2 ^ 60 ≤ δ * 2 ^ 60) :
    ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 40 ≤ (modB δ X Y : ℝ) := by
  obtain ⟨e1, e2⟩ := wave_forms r h3 t j hj
  have h := norm_le_modB (z := iteratedDeriv j (wt r.toCoef) t * ((1048576 : ℝ) : ℂ))
    (by rw [Complex.re_mul_ofReal, e1]; exact hX) (by rw [Complex.im_mul_ofReal, e2]; exact hY) δ hδ hδ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  calc _ = ‖iteratedDeriv j (wt r.toCoef) t‖ * 1048576 * 2 ^ 20 := by ring
    _ ≤ _ := h

/-- **The five numbers are upper bounds.** -/
theorem waveJ_le {N : Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {r : IntWave} (hr : RowOK r)
    (hP : PolSize r.toCoef t) (j : ℕ) (hj : j ≤ 4) : ‖iteratedDeriv j (wt r.toCoef) t‖ * 2 ^ 40 ≤ ((waveJ N r).get j : ℝ) := by
  have hk := hr.norm_k
  obtain ⟨h3, hp, hq, -, hh, c1, c2, hab⟩ := hr
  obtain ⟨a1, a1', b1, b1'⟩ := hab 0 (by simp)
  obtain ⟨a2, a2', b2, b2'⟩ := hab 1 (by simp)
  obtain ⟨a3, a3', b3, b3'⟩ := hab 2 (by simp)
  have hp' : |r.p| ≤ ((4 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hp
  have hE : CS (ph r.toCoef t) (CI.mul (pick N.U r.p) (pick N.V r.q)) (2 ^ 20) := by
    refine (((hN.U r.p hp).mul (hN.V r.q hq) (by norm_num) (by norm_num)).weaken (2 ^ 20) (by norm_num)).congr ?_
    rw [ph_eq, aU, aV]
    simp only [IntWave.toCoef]
    push_cast
    ring
  have hf : Ap (ph r.toCoef t) (r.p * N.A + (2 * r.q - r.p) * N.B) 105304 13 := by
    refine ((((hN.A.imul r.p 4 hp').add (hN.B.imul (2 * r.q - r.p) 12 hh))).congr (ph_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph_le _ _).trans (by exact_mod_cast hk)
  have ha : Ap (ph1 r.toCoef t) ((2 * r.q - r.p) * N.B' - r.p * N.A') 105304 13 := by
    refine ((((hN.B'.imul (2 * r.q - r.p) 12 hh).sub (hN.A'.imul r.p 4 hp'))).congr (ph1_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph1_le _ _).trans (by exact_mod_cast hk)
  have hS := sinJ_ap hf ha hE.1 hE.2
  have hQ := polJ_ap hS hP hN.z3.1 hN.z3.2 hs0
  obtain ⟨⟨_, u0⟩, ⟨_, u1⟩, ⟨_, u2⟩, ⟨_, u3⟩, ⟨_, u4⟩⟩ := partJ_ap hN hS hQ c1 a1 a2 a3 b1 b2 b3
  obtain ⟨⟨_, v0⟩, ⟨_, v1⟩, ⟨_, v2⟩, ⟨_, v3⟩, ⟨_, v4⟩⟩ := partJ_ap hN hS hQ c2 a1' a2' a3' b1' b2' b3'
  interval_cases j
  · exact part_le h3 0 (by norm_num) u0 v0 (by norm_num)
  · exact part_le h3 1 (by norm_num) u1 v1 (by norm_num)
  · exact part_le h3 2 (by norm_num) u2 v2 (by norm_num)
  · exact part_le h3 3 (by norm_num) u3 v3 (by norm_num)
  · exact part_le h3 4 (by norm_num) u4 v4 (by norm_num)

end

end E99Hoop.Sound.Bounds
