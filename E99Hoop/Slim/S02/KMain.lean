module

public import E99Hoop.Slim.S02.KRow
public import E99Hoop.Slim.S02.KPole
public import E99Hoop.Slim.S02.PJoin
public import E99Hoop.Slim.S02.POff
public import E99Hoop.Cert.Interp
public import E99Hoop.Cert.EStage
public import E99Hoop.Cert.RoundErr

@[expose] public section

/-!
# The digits of `circK` are right to one unit

From `PMain`, by a script: the factor from the list `K`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert

noncomputable section

variable {K : List ℕ} {s : List ℤ} {Q : Par} {k : CP}

/- ### The cut digit -/

theorem F_pos' (h : GoodF Q k) : 0 < k.F := by have := h.h9; omega

theorem m_sX (h : GoodF Q k) : Q.sX + k.sm = k.sg + Q.se := by have := h.good.sX_add; have := h.h3; omega

theorem m_cut (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} {G1 G2 E1 E2 : ℝ} (hg1 : |(g1 : ℝ) - 2 ^ k.sg * G1| ≤ 2 ^ k.sg / 2 ^ k.sm / 16)
    (hg2 : |(g2 : ℝ) - 2 ^ k.sg * G2| ≤ 2 ^ k.sg / 2 ^ k.sm / 16) (hG1 : |G1| ≤ 27 / 20 * 2 ^ Q.L / 16) (hG2 : |G2| ≤ 27 / 20 * 2 ^ Q.L / 16)
    (he1 : |(e1 : ℝ) - 2 ^ Q.se * E1| ≤ 1281) (he2 : |(e2 : ℝ) - 2 ^ Q.se * E2| ≤ 1281) (hE1 : |E1| ≤ 2) (hE2 : |E2| ≤ 2) :
    |(((g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX : ℤ) : ℝ) - 2 ^ k.sm * (G1 * E1 + G2 * E2)| ≤ 1 := by
  have f := Tab.floor_err (g1 * e1 + g2 * e2) (k := Q.sX) (by have := h.good.sX_lo; omega)
  have eX : (2 : ℝ) ^ Q.sX * 2 ^ k.sm = 2 ^ k.sg * 2 ^ Q.se := by rw [← pow_add, ← pow_add, m_sX h]
  have sM : (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 ≤ 2 ^ Q.se := by
    calc (2 : ℝ) ^ k.sm * 2 ^ Q.L * 4096 = 2 ^ (k.sm + Q.L + 12) := by rw [pow_add, pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h.h5
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
  have L1 : (1 : ℝ) ≤ 2 ^ Q.L := one_le_pow₀ (by norm_num)
  have A0 : (0 : ℝ) < 2 ^ k.sg := by positivity
  have X0 : (0 : ℝ) < 2 ^ Q.sX := by positivity
  generalize (2 : ℝ) ^ k.sg = A at *
  generalize (2 : ℝ) ^ Q.se = S at *
  generalize (2 : ℝ) ^ k.sm = M at *
  generalize (2 : ℝ) ^ Q.L = Λ at *
  generalize (2 : ℝ) ^ Q.sX = X at *
  have M0 : 0 < M := by linarith [show (0 : ℝ) < 2 ^ 20 by positivity]
  have S1 : 4096 * 2 ^ 20 ≤ S := by nlinarith
  -- one product
  have key : ∀ {g e : ℤ} {G E : ℝ}, |(g : ℝ) - A * G| ≤ A / M / 16 → |G| ≤ 27 / 20 * Λ / 16 → |(e : ℝ) - S * E| ≤ 1281 → |E| ≤ 2 →
      |(g : ℝ) * e - A * S * (G * E)| ≤ 3 / 16 * X := by
    intro g e G E a b c d
    have e1 : |(e : ℝ)| ≤ 2 * S + 1281 := by
      have h1 := abs_add_le ((e : ℝ) - S * E) (S * E)
      rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < S)] at h1
      nlinarith
    have hX : X = A * S / M := by rw [eq_div_iff M0.ne', eX]
    rw [show (g : ℝ) * e - A * S * (G * E) = (g - A * G) * e + A * G * (e - S * E) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos A0]
    have h1 := mul_le_mul a e1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left b A0.le) c (abs_nonneg _) (by positivity)
    have h3 : 3 / 16 * X - (A / M / 16 * (2 * S + 1281) + A * (27 / 20 * Λ / 16) * 1281) = A / M * (S / 16 - 1281 / 16 - 27 / 320 * 1281 * (M * Λ)) := by
      rw [hX]; field_simp; ring
    have h4 : 0 ≤ A / M * (S / 16 - 1281 / 16 - 27 / 320 * 1281 * (M * Λ)) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have k1 := key hg1 hG1 he1 hE1
  have k2 := key hg2 hG2 he2 hE2
  have h5 : |((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2)| ≤ 3 / 8 := by
    rw [show ((g1 * e1 + g2 * e2 : ℤ) : ℝ) / X - M * (G1 * E1 + G2 * E2) = (((g1 : ℝ) * e1 - A * S * (G1 * E1)) + ((g2 : ℝ) * e2 - A * S * (G2 * E2))) / X by
      rw [← eX]; push_cast; field_simp; ring, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    linarith [abs_add_le ((g1 : ℝ) * e1 - A * S * (G1 * E1)) ((g2 : ℝ) * e2 - A * S * (G2 * E2))]
  have h6 := abs_sub_le _ _ _ |>.trans (add_le_add f h5)
  linarith

theorem m_zero (h : GoodF Q k) {g1 g2 e1 e2 : ℤ} (hg1 : 2 * |g1| ≤ 3 * 2 ^ Q.sm) (hg2 : 2 * |g2| ≤ 3 * 2 ^ Q.sm) (he1 : |e1| ≤ 1281) (he2 : |e2| ≤ 1281) :
    (g1 * e1 + g2 * e2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX = 0 := by
  have hX := h.good.sX_add
  have h8 := h.h8
  have e : (2 : ℤ) ^ Q.sX = 2 * 2 ^ (Q.sX - 1) := pow_pred (by omega)
  have b : (3843 : ℤ) * 2 ^ Q.sm < 2 ^ (Q.sX - 1) := by
    calc (3843 : ℤ) * 2 ^ Q.sm < 2 ^ 13 * 2 ^ Q.sm := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ (13 + Q.sm) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have key : ∀ {g e : ℤ}, 2 * |g| ≤ 3 * 2 ^ Q.sm → |e| ≤ 1281 → 2 * |g * e| ≤ 3843 * 2 ^ Q.sm := fun {g e} a b => by
    rw [abs_mul]; nlinarith [abs_nonneg g, abs_nonneg e]
  have k1 := key hg1 he1
  have k2 := key hg2 he2
  have k3 := abs_le.1 (abs_add_le (g1 * e1) (g2 * e2) |>.trans (by linarith : _ ≤ (3843 : ℤ) * 2 ^ Q.sm))
  exact Int.ediv_eq_zero_of_lt (by linarith [k3.1]) (by rw [e]; linarith [k3.2])

/- ### The nodes -/

theorem m_n (h : GoodF Q k) : Q.n / 6 * 6 = Q.n := Nat.div_mul_cancel h.six

theorem m_sin (h : GoodF Q k) {r j : ℕ} (hx : ¬Q.mm * (Q.n / 6) ∣ r + Q.mm * j) : Real.sin (3 * nodeB Q r j) ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h0
  have e1 : Q.nn = 6 * (Q.mm * (Q.n / 6)) := by rw [h.good.nn_eq]; nth_rewrite 1 [← m_n h]; ring
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e2 : (Q.nn : ℝ) = 6 * ((Q.mm * (Q.n / 6) : ℕ) : ℝ) := by exact_mod_cast e1
  refine hx (Int.natCast_dvd_natCast.1 ⟨z, ?_⟩)
  have h3 : (z : ℝ) * Q.nn = 6 * ((r + Q.mm * j : ℕ) : ℝ) := by
    unfold nodeB at hz
    have := Real.pi_ne_zero
    field_simp at hz
    linarith
  rw [e2] at h3
  have h4 : ((r + Q.mm * j : ℕ) : ℝ) = ((Q.mm * (Q.n / 6) : ℕ) : ℝ) * z := by linarith
  exact Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]; exact h4)

theorem m_pole (h : GoodF Q k) (a : ℕ) : nodeB Q 0 (Q.n / 6 * a) = π / 3 * a := by
  have p0 : (0 : ℝ) < Q.nn := by exact_mod_cast h.good.nn_pos
  have e1 : 6 * (0 + Q.mm * (Q.n / 6 * a)) = Q.nn * a := by rw [h.good.nn_eq]; nth_rewrite 2 [← m_n h]; ring
  have e2 : 6 * ((0 + Q.mm * (Q.n / 6 * a) : ℕ) : ℝ) = Q.nn * a := by exact_mod_cast e1
  unfold nodeB
  rw [div_eq_iff p0.ne']
  linear_combination π / 3 * e2

/- ### The last step of a row -/

theorem m_sparse {F h : ℕ} (hF : 0 < F) (hh : 0 < h) : IsPack F (h * 6) (rep (F * h) 6) (fun j => if j % h = 0 then 1 else 0) := by
  have h1 : IsPack F h 1 (fun j => if j = 0 then 1 else 0) := by simp [IsPack, hh]
  have h2 := IsPack.nest (rep_pack (w := h * F) (by positivity) 6) h1
  rw [mul_one, mul_comm h F] at h2
  exact h2.congr fun i _ => by simp

theorem m_row (h : GoodF Q k) (hsX : k.sm ≤ Q.sx) {r : ℕ} {w : IntWave} {x : ℤ} {l : List ℕ} {v u : ℕ → ℤ} (hj : IsPack k.F Q.n (join Q k l) (fun j => v j + Q.bX))
    (hp : r = 0 → IsPack k.F (Q.n / 6 * 6) (poleR K k (Q.n / 6) w x) (fun j => if j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) + 2 ^ k.sm else 0))
    (hv : ∀ j < Q.n, -2 ^ k.sm ≤ v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) :
    IsPack k.F Q.n (rowO K Q k (Q.n / 6) r w x l) (fun j => (v j + if r = 0 ∧ j % (Q.n / 6) = 0 then u (j / (Q.n / 6)) else 0) + 2 ^ k.sm) := by
  have hF : 0 < k.F := by have := h.h9; omega
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  have hb : 2 ^ k.sm ≤ Q.bX := Nat.pow_le_pow_right (by norm_num) (hsX.trans h.good.bx_sx)
  have c1 : IsPack k.F Q.n ((Q.bX - 2 ^ k.sm) * rep k.F (Q.n / 6 * 6)) (fun _ => (Q.bX : ℤ) - 2 ^ k.sm) := by
    rw [m_n h]
    exact (const_pack hF Q.n (Q.bX - 2 ^ k.sm)).congr fun _ _ => by push_cast [Nat.cast_sub hb]; ring
  cases r with
  | zero =>
    have s1 := (m_sparse hF hh).smul (2 ^ k.sm)
    have s2 := hp rfl
    rw [m_n h] at s1 s2
    refine IsPack.congr (x := rowO K Q k (Q.n / 6) 0 w x l) ((hj.add s2).sub (c1.add s1) fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] at this ⊢ <;> push_cast <;> linarith
    · by_cases c : j % (Q.n / 6) = 0 <;> simp only [c, true_and, if_true, if_false] <;> push_cast <;> ring
  | succ r =>
    refine IsPack.congr (x := rowO K Q k (Q.n / 6) (r + 1) w x l) (hj.sub c1 fun j hj' => ?_) fun j hj' => ?_
    · have := hv j hj'
      simp only [Nat.succ_ne_zero, false_and, if_false] at this
      linarith
    · simp only [Nat.succ_ne_zero, false_and, if_false]
      ring

/- ### One wave at one class of nodes -/

theorem m_wave (h : GoodF Q k) (hsm : k.sm ≤ 62) {r : ℕ} (hr : r < Q.mm) {w : IntWave} (hw : WOK K s w) (hG : ∀ β : ℝ, ‖gw (S04.chg s w.toCoef) β‖ ≤ 3 / 10) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hes : es.length = Q.nc ∧ ∀ z < Q.nc, IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).re (fun l => (e (Q.c * z + l)).1 + 2 ^ (Q.se + 1)) ∧
      IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).im (fun l => (e (Q.c * z + l)).2 + 2 ^ (Q.se + 1)))
    (he : ∀ j < Q.n, 16 * |(e j).1| ≤ 17 * 2 ^ Q.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ Q.se)
    (hd : ∀ j < Q.n, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281 ∧
      |((e j).2 : ℝ) - 2 ^ Q.se * Real.sin (phase 1 (nodeB Q r j) w.p.natAbs (wv w))| ≤ 1281) :
    ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n (waveF K Q k (Q.n / 6) r (baseQ Q k r) w es).re (fun j => (td j).1 + 2 ^ k.sm) ∧
        IsPack k.F Q.n (waveF K Q k (Q.n / 6) r (baseQ Q k r) w es).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
      ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧ |((td j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hh : 0 < Q.n / 6 := by have := m_n h; have := h.good.n_pos; omega
  obtain ⟨g1, p1, q1⟩ := rowG_spec h hr hw (f := fI) hw.sI
  obtain ⟨g2, p2, q2⟩ := rowG_spec h hr hw (f := fN) hw.sN
  obtain ⟨j1, j2⟩ := join_spec h (G := ⟨rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fI w) (mu K k w), rowG Q k (Q.n / 6) (baseQ Q k r) (coefs fN w) (mu K k w)⟩)
    (fun j hj => ⟨(q1 j hj).1, (q2 j hj).1⟩) p1 p2 hes he
  obtain ⟨u1, P1, U1⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.1) fun a ha => by
    have h1 := (Complex.abs_re_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  obtain ⟨u2, P2, U2⟩ := poleR_spec (h := Q.n / 6) hh (F_pos' h) hsm hw (x := w.c.2) fun a ha => by
    have h1 := (Complex.abs_im_le_norm _).trans (hG (π / 3 * a)); rw [(gw_pole hw ha).1] at h1; simp at h1; linarith
  set v1 : ℕ → ℤ := fun j => (g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv1
  set v2 : ℕ → ℤ := fun j => (g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX with hv2
  -- the digits, the six nodes included
  have all : ∀ j < Q.n, |((v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).re| ≤ 1 ∧
      |((v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0 : ℤ) : ℝ) - 2 ^ k.sm * (gw (S04.chg s w.toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro j hj
    obtain ⟨d1, d2⟩ := hd j hj
    obtain ⟨m1, a1, b1⟩ := q1 j hj
    obtain ⟨m2, a2, b2⟩ := q2 j hj
    have e1 : ∀ φ : ℝ, |((e j).1 : ℝ) - 2 ^ Q.se * Real.cos φ| ≤ 1281 → |(((e j).1 - 2 ^ Q.se : ℤ) : ℝ) - 2 ^ Q.se * (Real.cos φ - 1)| ≤ 1281 := fun φ hφ => by
      refine le_of_eq_of_le (congrArg _ ?_) hφ; push_cast; ring
    by_cases c : r = 0 ∧ j % (Q.n / 6) = 0
    · obtain ⟨rfl, c0⟩ := c
      have hja : Q.n / 6 * (j / (Q.n / 6)) = j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c0)
      have ha : j / (Q.n / 6) < 6 := (Nat.div_lt_iff_lt_mul hh).2 (by have := m_n h; omega)
      rw [if_pos ⟨rfl, c0⟩, if_pos ⟨rfl, c0⟩]
      generalize j / (Q.n / 6) = a at *
      rw [← hja, m_pole h] at d1 d2 ⊢
      obtain ⟨V, one⟩ := gw_pole hw ha
      have o1 : Real.cos (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, one, Complex.one_re]
      have o2 : Real.sin (phase 1 (π / 3 * a) w.p.natAbs (wv w)) = 0 := by rw [← Complex.exp_ofReal_mul_I_im, one, Complex.one_im]
      rw [hja] at d1 d2 ⊢
      rw [o1, mul_one] at d1
      rw [o2, mul_zero, sub_zero] at d2
      have d1' : |(e j).1 - 2 ^ Q.se| ≤ 1281 := by exact_mod_cast d1
      have d2' : |(e j).2| ≤ 1281 := by exact_mod_cast d2
      have z1 : v1 j = 0 := by
        have := m_zero h (g1 := g1 j) (g2 := -g2 j) m1 (by rwa [abs_neg]) d1' d2'
        rw [hv1]; simpa only [neg_mul, ← sub_eq_add_neg] using this
      have z2 : v2 j = 0 := m_zero h m1 m2 d2' d1'
      rw [z1, z2, zero_add, zero_add, V]
      simpa using And.intro (U1 a ha) (U2 a ha)
    · rw [if_neg c, if_neg c, add_zero, add_zero]
      have hs : Real.sin (3 * nodeB Q r j) ≠ 0 := m_sin h fun hdv => c <| by
        have h1 : r = 0 := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_left (Dvd.intro _ rfl)).1 (dvd_trans (Dvd.intro _ rfl) hdv)) hr
        subst h1
        rw [zero_add] at hdv
        exact ⟨rfl, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left h.good.mm_pos hdv)⟩
      set φ : ℝ := phase 1 (nodeB Q r j) w.p.natAbs (wv w) with hφ
      have s1 : |Real.cos φ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
      have s2 : |Real.sin φ| ≤ 2 := (Real.abs_sin_le_one φ).trans (by norm_num)
      rw [gw_wave hw hs, ← hφ]
      constructor
      · have := m_cut h (g1 := g1 j) (g2 := -g2 j) (G2 := -gpart K fN w (nodeB Q r j)) a1
          (by rw [← abs_neg]; refine le_of_eq_of_le (congrArg _ ?_) a2; push_cast; ring) b1 (by rwa [abs_neg]) (e1 φ d1) d2 s1 s2
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) this
        · rw [hv1]; simp only [neg_mul, ← sub_eq_add_neg]
        · congr 1
          simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          ring
      · have := m_cut h (g1 := g1 j) (g2 := g2 j) a1 a2 b1 b2 d2 (e1 φ d1) s2 s1
        refine le_of_eq_of_le (congrArg _ (congrArg₂ _ rfl ?_)) this
        congr 1
        simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        ring
  -- they are small
  have lo : ∀ (z : ℤ) (y : ℝ), |(z : ℝ) - 2 ^ k.sm * y| ≤ 1 → |y| ≤ 3 / 10 → -2 ^ k.sm ≤ z := by
    intro z y h1 h2
    have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ k.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
    have h3 : (-2 ^ k.sm : ℝ) ≤ z := by nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
    exact_mod_cast h3
  refine ⟨fun j => (v1 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u1 (j / (Q.n / 6)) else 0, v2 j + if r = 0 ∧ j % (Q.n / 6) = 0 then u2 (j / (Q.n / 6)) else 0), ⟨?_, ?_⟩, all⟩
  · exact m_row h h.h11 j1 (fun _ => P1) fun j hj => lo _ _ (all j hj).1 ((Complex.abs_re_le_norm _).trans (hG _))
  · exact m_row h h.h11 j2 (fun _ => P2) fun j hj => lo _ _ (all j hj).2 ((Complex.abs_im_le_norm _).trans (hG _))

/- ### The groups -/

theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi

def iw0 : IntWave := ⟨0, 0, (0, 0), [], []⟩

theorem re_im_le (z : ℂ) : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (|z.re| - |z.im|)]

/-- The bound for each wave of a table. -/
def GB (s : List ℤ) (T : List IntWave) : Prop := ∀ (β : ℝ) (p i : ℕ), p < 5 → i < ((groupsI T).getD p []).length →
  ‖gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) β‖ ≤ 3 / 10

theorem k_num (s : List ℤ) (T : List IntWave) {p : ℕ} : waveNum (wavesOf (groupsC s T)) p = ((groupsI T).getD p []).length := by
  unfold waveNum wavesOf
  have h : ∀ (Ws : List (List WaveCoef)) (f : WaveCoef → PairCert.Wave), ((Ws.map fun g : List WaveCoef => g.map f).getD p []).length = (Ws.getD p []).length := by
    intro Ws f
    have := List.getD_map Ws [] (n := p) (fun g : List WaveCoef => g.map f)
    rw [List.map_nil] at this
    rw [this, List.length_map]
  rw [h, groupsC_getD, List.length_map]

theorem k_at (s : List ℤ) (T : List IntWave) {p i : ℕ} (hi : i < ((groupsI T).getD p []).length) :
    waveAt (groupsC s T) p i = S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef := by
  unfold waveAt
  rw [groupsC_getD, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem k_GB {T : List IntWave} (h : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) : GB s T := by
  intro β p i hp hi
  refine le_trans (List.single_le_sum (fun x hx => ?_) _ ?_) (h β)
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  · rw [groupsC_flatten, List.map_map]
    refine List.mem_map.2 ⟨((groupsI T).getD p []).getD i iw0, ?_, rfl⟩
    exact List.mem_flatten.2 ⟨_, getD_mem _ [] (by simpa [groupsI] using hp), getD_mem _ iw0 hi⟩

/- ### All waves, all classes -/

theorem m_ang (h : GoodF Q k) (r j : ℕ) : 2 * π * j / Q.n + ang (r * 2 ^ (20 - Q.L)) = nodeB Q r j := by
  have e1 : (2 : ℝ) ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
  have e2 : (Q.nn : ℝ) = 12 * 2 ^ Q.L := by unfold Par.nn; push_cast; ring
  have e3 : (Q.nn : ℝ) = Q.mm * Q.n := by exact_mod_cast h.good.nn_eq
  have n0 : (0 : ℝ) < Q.n := by exact_mod_cast h.good.n_pos
  have m0 : (0 : ℝ) < Q.mm := by exact_mod_cast h.good.mm_pos
  have h1 : 2 * π * j / Q.n = 2 * π * (Q.mm * j) / Q.nn := by rw [e3]; field_simp
  have h2 : ang (r * 2 ^ (20 - Q.L)) = 2 * π * r / Q.nn := by unfold ang; rw [e2, ← e1]; push_cast; field_simp; ring
  rw [h1, h2, nodeB]
  push_cast
  ring

theorem m_circ (G : Glob) (gs : List (List IntWave)) : circK K Q k G gs = mapL (classF K Q k G gs (coR Q k) (siR Q k) Q.nn Q.mm (Q.n / 6)) (iota 0 Q.mm) := rfl

theorem circK_ok {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T))
    (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsC s T)) :
    ∃ td : Dig, ∀ r < Q.mm, ((circK K Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circK K Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, (IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td r p i j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td r p i j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td r p i j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td r p i j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
  have hGB := k_GB hS
  have gl : (groupsI T).length = 5 := by simp [groupsI]
  have wn : ∀ p, waveNum G.groups p = ((groupsI T).getD p []).length := fun p => by rw [hg, k_num]
  have hn := h.good.n_pos
  have hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5 := by
    rw [hg]
    intro g hg' w hw
    obtain ⟨g', h1, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨w', h2, rfl⟩ := List.mem_map.1 hw
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 h1
    exact Nat.lt_succ_of_le ((hWs.2 p (hWs.1 ▸ hp)).2 w' (by rw [List.getD_eq_getElem _ _ hp]; exact h2)).2
  have se : (1 : ℝ) + 2 ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1281 := by
    have s1 : (2 : ℝ) ^ Q.se * 2 ≤ 2 ^ Q.su := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h.good.se_hi
    have : (2 : ℝ) ^ Q.se * (2560 / 2 ^ Q.su) ≤ 1280 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    linarith
  have key : ∀ r < Q.mm, ((circK K Q k G (groupsI T)).getD r []).length = 5 ∧ ∀ p < 5, (((circK K Q k G (groupsI T)).getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, ∃ td : ℕ → ℤ × ℤ, (IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td j).1 + 2 ^ k.sm) ∧
          IsPack k.F Q.n ((((circK K Q k G (groupsI T)).getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td j).2 + 2 ^ k.sm)) ∧
        ∀ j < Q.n, |((td j).1 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).re| ≤ 1 ∧
          |((td j).2 : ℝ) - 2 ^ k.sm * (gw (S04.chg s (((groupsI T).getD p []).getD i iw0).toCoef) (nodeB Q r j)).im| ≤ 1 := by
    intro r hr
    have h1 : r * 2 ^ (20 - Q.L) * Q.n < 12582912 := by
      have e0 : 2 ^ (20 - Q.L) * 2 ^ Q.L = 2 ^ 20 := by rw [← pow_add]; congr 1; have := h.L_hi; omega
      calc r * 2 ^ (20 - Q.L) * Q.n = 2 ^ (20 - Q.L) * (r * Q.n) := by ring
        _ < 2 ^ (20 - Q.L) * (Q.mm * Q.n) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr hn) (by positivity)
        _ = 12 * (2 ^ (20 - Q.L) * 2 ^ Q.L) := by rw [← h.good.nn_eq, Par.nn]; ring
        _ = 12582912 := by rw [e0]; norm_num
    have h6 : 6 ≤ Q.n := Nat.le_of_dvd hn h.six
    obtain ⟨ed, ⟨L5, E1⟩, E2, E3⟩ := eStage Q G M 1 (offF Q (r * 2 ^ (20 - Q.L))) h.good hG (by norm_num) le_rfl (offF_ok h.su_hi (by nlinarith))
      ((Nat.le_div_iff_mul_le hn).2 h1.le) (by rw [hg]; simp [wavesOf, groupsC, groupsI]) hq
    generalize hEt : eTable Q.con G.groups _ = Et at L5 E1
    have cr : (circK K Q k G (groupsI T)).getD r [] = zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF K Q k (Q.n / 6) r (baseQ Q k r)) g e) (groupsI T) Et := by
      rw [m_circ, mapL_eq, getD_mapX _ _ _ 0 _ (by rw [len_iota]; exact hr), getD_iota _ _ _ hr, ← hEt]
      rfl
    refine ⟨by rw [cr, zipL_eq, List.length_zipWith, gl, L5]; rfl, fun p hp => ?_⟩
    obtain ⟨Lp, Ei⟩ := E1 p hp
    rw [wn] at Lp Ei
    have c2 : ((circK K Q k G (groupsI T)).getD r []).getD p [] = zipL (waveF K Q k (Q.n / 6) r (baseQ Q k r)) ((groupsI T).getD p []) (Et.getD p []) := by
      rw [cr, zipL_eq, getD_zip' _ _ _ p [] [] [] (by rw [gl]; exact hp) (by rw [L5]; exact hp)]
    refine ⟨by rw [c2, zipL_eq, List.length_zipWith, Lp, min_self], fun i hi => ?_⟩
    have hi' : i < waveNum G.groups p := by rw [wn]; exact hi
    have mw := getD_mem ((groupsI T).getD p []) iw0 hi
    have ww : (G.groups.getD p []).getD i ⟨0, true⟩ = wv (((groupsI T).getD p []).getD i iw0) := by rw [hg, Round.wavesOf_at, k_at s T hi]; rfl
    have wp : (((groupsI T).getD p []).getD i iw0).p = p := ((hWs.2 p hp).2 _ (by rw [groupsC_getD]; exact List.mem_map.2 ⟨_, mw, rfl⟩)).1
    rw [c2, zipL_eq, getD_zip' _ _ _ i iw0 [] _ hi (by rw [Lp]; exact hi)]
    refine m_wave h hsm hr (hT p hp _ mw) (fun β => hGB β p i hp hi) (Ei i hi) (E2 p hp i hi') fun j hj => ?_
    have e3 := E3 p hp i hi' j hj
    rw [ww, show (offF Q (r * 2 ^ (20 - Q.L))).f = r * 2 ^ (20 - Q.L) from rfl, m_ang h] at e3
    rw [wp, Int.natAbs_natCast]
    exact ⟨e3.1.trans se, e3.2.trans se⟩
  choose! td htd using fun r hr p hp i hi => ((key r hr).2 p hp).2 i hi
  exact ⟨td, fun r hr => ⟨(key r hr).1, fun p hp => ⟨((key r hr).2 p hp).1, fun i hi => htd r hr p hp i hi⟩⟩⟩

/-- The parts of all waves together are small. -/
theorem m_bd {Ws : List (List WaveCoef)} (hWs : WavesOK Ws) (hS : ∀ β : ℝ, (Ws.flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) {P : Par} (h20 : 20 ≤ P.sm) {td : Dig}
    (hd : CircOK P Ws td) : CircBd P (wavesOf Ws) td := by
  intro r hr j hj
  set β : ℝ := 2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn with hβ
  have M1 : (2 : ℝ) ^ 20 ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) h20
  have key : ∀ x y : ℝ, |x - 2 ^ P.sm * y| ≤ 1 → |x| ≤ 2 ^ P.sm * |y| + 1 := fun x y hxy => by
    have := abs_add_le (x - 2 ^ P.sm * y) (2 ^ P.sm * y)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P.sm)] at this
    linarith
  have h1 : ∀ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤
      2 ^ P.sm * (3 / 2 * ∑ i ∈ Finset.range (Ws.getD p []).length, ‖gw (waveAt Ws p i) β‖) + 18 := by
    intro p hp
    have hp5 := Finset.mem_range.1 hp
    have h2 : ∀ i ∈ Finset.range (Ws.getD p []).length, |((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)| ≤ 2 ^ P.sm * (3 / 2 * ‖gw (waveAt Ws p i) β‖) + 2 := fun i hi => by
      obtain ⟨a, b⟩ := hd r hr p hp5 i (Finset.mem_range.1 hi) j hj
      have := mul_le_mul_of_nonneg_left (re_im_le (gw (waveAt Ws p i) β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm)
      linarith [key _ _ a, key _ _ b]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ((Ws.getD p []).length : ℝ) ≤ 9 := by exact_mod_cast (hWs.2 p hp5).1
    linarith
  have h3 := Finset.sum_le_sum h1
  have h4 := sum_groups Ws (fun w : WaveCoef => ‖gw w β‖) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
  rw [hWs.1] at h4
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h5 := mul_le_mul_of_nonneg_left (h4.le.trans (hS β)) (by positivity : (0 : ℝ) ≤ 2 ^ P.sm * (3 / 2))
  simp only [Round.wavesOf_num]
  have h6 : (2 : ℝ) * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length, (|((td r p i j).1 : ℝ)| + |((td r p i j).2 : ℝ)|) ≤ 2 ^ P.sm := by
    rw [nsmul_eq_mul] at h3
    unfold waveAt at h3
    norm_num only at M1 h3
    linarith
  exact_mod_cast h6

/-- **The circle table by computation.** -/
theorem circK_sound {T : List IntWave} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T))
    (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (h : GoodF Q k) (hsm : k.sm ≤ 62) {G : Glob} {M : ℕ} (hG : PowOK Q G M)
    (hg : G.groups = wavesOf (groupsC s T)) {P : Par} (hP : P.F = k.F ∧ P.sm = k.sm ∧ P.c = Q.c ∧ P.nc = Q.nc ∧ P.L = Q.L) :
    ∃ td : Dig, CircHolds P (wavesOf (groupsC s T)) (circK K Q k G (groupsI T)) td ∧ CircBd P (wavesOf (groupsC s T)) td ∧ CircOK P (groupsC s T) td := by
  obtain ⟨td, H⟩ := circK_ok hT hWs hS h hsm hG hg
  obtain ⟨a1, a2, a3, a4, a5⟩ := hP
  have en : P.n = Q.n := by unfold Par.n; rw [a3, a4]
  have em : P.mm = Q.mm := by unfold Par.mm; rw [a3, a4, a5]
  have eN : P.nn = Q.nn := by unfold Par.nn; rw [a5]
  have ok : CircOK P (groupsC s T) td := by
    intro r hr p hp i hi j hj
    rw [groupsC_getD, List.length_map] at hi
    rw [en] at hj
    rw [em] at hr
    rw [k_at s T hi, a2, em, eN]
    exact (((H r hr).2 p hp).2 i hi).2 j hj
  refine ⟨td, ⟨?_, fun r hr => ?_⟩, m_bd hWs hS (by rw [a2]; exact h.sm_lo) ok, ok⟩
  · rw [em, m_circ, mapL_eq, List.length_map, len_iota]
  · rw [em] at hr
    refine ⟨(H r hr).1, fun p hp => ?_⟩
    rw [k_num, a1, a2, en]
    exact ⟨((H r hr).2 p hp).1, fun i hi => (((H r hr).2 p hp).2 i hi).1⟩

end

end E99Hoop.Slim.S02.Kn
