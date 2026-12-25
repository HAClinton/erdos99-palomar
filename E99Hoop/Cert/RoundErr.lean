module

public import E99Hoop.Cert.RoundCorner

@[expose] public section

/-!
# Rounding, third part: one wave, and the errors added up (push PAIRCERT, helper D)

* `waveErr`: the product `T·(G₁E₁ + G₂E₂ + G₃E₃)/2` with errors in every factor;
* `errNum`: the constants of `ErrBound`;
* `flat_sum`, `wavesOf_at`: sums over the groups, the kernel's description of a wave;
* `Vint_re`: `Vint` as the real part of a sum of products of complex numbers; `Xint_cut`: the cut of `X`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

namespace Round

/- ### Products with errors -/

theorem prod_err {G G' E E' : ℂ} {γ b ε : ℝ} (h1 : ‖G' - G‖ ≤ γ) (h2 : ‖G‖ ≤ b) (h3 : ‖E‖ ≤ 1) (h4 : ‖E' - E‖ ≤ ε) :
    ‖G' * E' - G * E‖ ≤ (1 + ε) * γ + ε * b := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans h1
  have hb : 0 ≤ b := (norm_nonneg _).trans h2
  have h5 : ‖E'‖ ≤ 1 + ε := by
    have : E' = E + (E' - E) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add h3 h4)
  have e1 : G' * E' - G * E = (G' - G) * E' + G * (E' - E) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_comm (1 + ε)]
    exact mul_le_mul h1 h5 (norm_nonneg _) hγ
  · rw [norm_mul, mul_comm ε]
    exact mul_le_mul h2 h4 (norm_nonneg _) hb

theorem waveErr {T T' X' G₁ G₂ G₃ G₁' G₂' G₃' E₁ E₂ E₃ E₁' E₂' E₃' : ℂ} {γ₁ γ₂ γ₃ b₁ b₂ b₃ ε ξ τ : ℝ} (hT : ‖T‖ ≤ 1) (hT' : ‖T' - T‖ ≤ τ)
    (g1 : ‖G₁' - G₁‖ ≤ γ₁) (g2 : ‖G₂' - G₂‖ ≤ γ₂) (g3 : ‖G₃' - G₃‖ ≤ γ₃) (k1 : ‖G₁‖ ≤ b₁) (k2 : ‖G₂‖ ≤ b₂) (k3 : ‖G₃‖ ≤ b₃)
    (n1 : ‖E₁‖ ≤ 1) (n2 : ‖E₂‖ ≤ 1) (n3 : ‖E₃‖ ≤ 1) (e1 : ‖E₁' - E₁‖ ≤ ε) (e2 : ‖E₂' - E₂‖ ≤ ε) (e3 : ‖E₃' - E₃‖ ≤ ε)
    (hX : ‖X' - (G₁' * E₁' + G₂' * E₂' + G₃' * E₃') / 2‖ ≤ ξ) :
    ‖T' * X' - T * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2)‖ ≤
      (1 + τ) * (ξ + ((1 + ε) * (γ₁ + γ₂ + γ₃) + ε * (b₁ + b₂ + b₃)) / 2) + τ * ((b₁ + b₂ + b₃) / 2) := by
  have p1 := prod_err g1 k1 n1 e1
  have p2 := prod_err g2 k2 n2 e2
  have p3 := prod_err g3 k3 n3 e3
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hT'
  have q : ∀ {G E : ℂ} {b : ℝ}, ‖G‖ ≤ b → ‖E‖ ≤ 1 → ‖G * E‖ ≤ b := by
    intro G E b h1 h2
    rw [norm_mul]
    calc ‖G‖ * ‖E‖ ≤ ‖G‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ b := by rwa [mul_one]
  have two : ‖(2 : ℂ)‖ = 2 := by simp
  have hY : ‖(G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2‖ ≤ (b₁ + b₂ + b₃) / 2 := by
    rw [norm_div, two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (q k1 n1) (q k2 n2))) (q k3 n3))
  have hD : ‖X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2‖ ≤ ξ + ((1 + ε) * (γ₁ + γ₂ + γ₃) + ε * (b₁ + b₂ + b₃)) / 2 := by
    have e4 : X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2 = (X' - (G₁' * E₁' + G₂' * E₂' + G₃' * E₃') / 2) +
        ((G₁' * E₁' - G₁ * E₁) + (G₂' * E₂' - G₂ * E₂) + (G₃' * E₃' - G₃ * E₃)) / 2 := by ring
    rw [e4]
    refine (norm_add_le _ _).trans (add_le_add hX ?_)
    rw [norm_div, two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) p3)).trans (le_of_eq ?_)
    ring
  have hT2 : ‖T'‖ ≤ 1 + τ := by
    have : T' = T + (T' - T) := by ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add hT hT')
  have e5 : T' * X' - T * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) =
      T' * (X' - (G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) + (T' - T) * ((G₁ * E₁ + G₂ * E₂ + G₃ * E₃) / 2) := by ring
  rw [e5]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul hT2 hD (norm_nonneg _) (by linarith)
  · rw [norm_mul]
    exact mul_le_mul hT' hY (norm_nonneg _) hτ

/-- The constants. `S`, `W`, `V`: `1/2^sm`, `1/2^sw`, `1/2^sx`; `E`: the error of `E`; `u = eT/tt`. -/
theorem errNum {K gs S W V E u ε τ : ℝ} (hK : 0 ≤ K) (hgs : 0 ≤ gs) (hS : 0 ≤ S) (hW : 0 ≤ W) (hV : 0 ≤ V) (hE : 0 ≤ E) (hE2 : E ≤ 5 / 1000) (hu : 0 ≤ u)
    (hu2 : u ≤ 1 / 1000) (hε : ε = √2 * E) (hτ : τ = √2 * u * (2 + √2 * u)) :
    K * ((1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2)) + (1 + τ) * (1 + ε) / 2 * W * (72 * gs) + ((1 + τ) * ε + τ) / 2 * (15 * gs) ≤
      100 * K * S + 100 * gs * W + 12 * gs * E + 3 / 4 * K * V + 24 * gs * u := by
  have r0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have r1 : √2 ≤ 1.4143 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have a1 : √2 * u ≤ 1.4143 * u := mul_le_mul_of_nonneg_right r1 hu
  have a2 : √2 * E ≤ 1.4143 * E := mul_le_mul_of_nonneg_right r1 hE
  have a0 : 0 ≤ √2 * u := mul_nonneg r0 hu
  have t0 : 0 ≤ τ := by
    rw [hτ]
    exact mul_nonneg a0 (by linarith)
  have t1 : τ ≤ 2.84 * u := by
    rw [hτ]
    have : √2 * u * (2 + √2 * u) ≤ (1.4143 * u) * 2.0015 := mul_le_mul a1 (by linarith) (by linarith) (by linarith)
    linarith
  have t2 : 1 + τ ≤ 1.003 := by linarith
  have ε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg r0 hE
  have ε1 : ε ≤ 1.4143 * E := by rw [hε]; exact a2
  have ε2 : 1 + ε ≤ 1.0075 := by linarith
  -- the three parts
  have b1 : (1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2) ≤ 3 / 4 * V + 100 * S := by
    have c1 : √2 * (1 / 2) * V ≤ 1.4143 * (1 / 2) * V := mul_le_mul_of_nonneg_right (by linarith) hV
    have c2 : √2 * 5.6 * S ≤ 1.4143 * 5.6 * S := mul_le_mul_of_nonneg_right (by linarith) hS
    have c3 : (1 + ε) * (3 * (√2 * 5.6 * S)) ≤ 1.0075 * (3 * (1.4143 * 5.6 * S)) :=
      mul_le_mul ε2 (by linarith) (by positivity) (by norm_num)
    have c4 : (1 + τ) * (√2 * (1 / 2) * V + (1 + ε) * (3 * (√2 * 5.6 * S)) / 2) ≤ 1.003 * (1.4143 * (1 / 2) * V + 1.0075 * (3 * (1.4143 * 5.6 * S)) / 2) :=
      mul_le_mul t2 (by linarith) (by positivity) (by norm_num)
    refine c4.trans ?_
    linarith
  have b2 : (1 + τ) * (1 + ε) / 2 ≤ 1 := by
    have : (1 + τ) * (1 + ε) ≤ 1.003 * 1.0075 := mul_le_mul t2 ε2 (by linarith) (by norm_num)
    linarith
  have b3 : ((1 + τ) * ε + τ) / 2 * 15 ≤ 12 * E + 24 * u := by
    have : (1 + τ) * ε ≤ 1.003 * (1.4143 * E) := mul_le_mul t2 ε1 ε0 (by norm_num)
    linarith
  have d1 := mul_le_mul_of_nonneg_left b1 hK
  have d2 : (1 + τ) * (1 + ε) / 2 * W * (72 * gs) ≤ 1 * W * (72 * gs) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b2 hW) (by linarith)
  have d3 := mul_le_mul_of_nonneg_left b3 hgs
  have d4 : 0 ≤ W * gs := mul_nonneg hW hgs
  linarith

/- ### Sums over the groups -/

theorem sum_getD {α : Type} (l : List α) (d : α) (f : α → ℝ) : (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
    rfl

theorem flat_map_sum {α : Type} (l : List (List α)) (f : α → ℝ) : (l.flatten.map f).sum = (l.map fun g : List α => (g.map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- All waves, as pairs (group, number). -/
def pairs (Ws : List (List WaveCoef)) : Finset (Σ _ : ℕ, ℕ) := (Finset.range 5).sigma fun p : ℕ => Finset.range (Ws.getD p []).length

theorem flat_sum {Ws : List (List WaveCoef)} (h : Ws.length = 5) (f : WaveCoef → ℝ) : (Ws.flatten.map f).sum = ∑ x ∈ pairs Ws, f (waveAt Ws x.1 x.2) := by
  rw [flat_map_sum, sum_getD Ws [], h, pairs, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_getD _ _ f

theorem getD_map' {α β : Type} (l : List α) (f : α → β) (d : α) (n : ℕ) : (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem wavesOf_num (Ws : List (List WaveCoef)) (p : ℕ) : waveNum (wavesOf Ws) p = (Ws.getD p []).length := by
  have h := getD_map' Ws (fun g : List WaveCoef => g.map fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) [] p
  change (wavesOf Ws).getD p [] = _ at h
  rw [waveNum, h, List.length_map]

theorem wavesOf_at (Ws : List (List WaveCoef)) (p i : ℕ) :
    ((wavesOf Ws).getD p []).getD i ⟨0, true⟩ = ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩ := by
  have h := getD_map' Ws (fun g : List WaveCoef => g.map fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) [] p
  change (wavesOf Ws).getD p [] = _ at h
  rw [h]
  exact getD_map' (Ws.getD p []) (fun w : WaveCoef => (⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : Wave)) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩ i

theorem waveAt_mem {Ws : List (List WaveCoef)} {p i : ℕ} (hi : i < (Ws.getD p []).length) : waveAt Ws p i ∈ Ws.getD p [] := by
  rw [waveAt, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/- ### `Vint` and `Xint` as complex numbers -/

theorem Vint_re (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (σ : ℤ) (x y j : ℕ) :
    (Vint groups ct sn X σ x y j : ℝ) = ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p),
      (cz (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y), ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)) *
        cz (ct (p * x), σ * sn (p * x)) * cz (X p i j)).re := by
  unfold Vint Yint
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cz, Complex.mul_re, Complex.mul_im]
  push_cast
  ring

/-- The cut of `X`, scale 1. -/
theorem Xint_cut {P : Par} (h : P.Good) (td ed : Dig) (C₁ C₂ C₃ : Corner) (p i j : ℕ) :
    ‖cz (Xint P td ed [C₁, C₂, C₃] p i j) / ((2 ^ P.sx : ℝ) : ℂ) -
        (cz (Gint P td C₁ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₁.e p i ((j + C₁.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₂ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₂.e p i ((j + C₂.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ)) +
          cz (Gint P td C₃ p i j) / ((2 ^ P.sm : ℝ) : ℂ) * (cz (ed C₃.e p i ((j + C₃.rot) % P.n)) / ((2 ^ P.se : ℝ) : ℂ))) / 2‖ ≤
      √2 * (1 / 2) * (1 / 2 ^ P.sx) := by
  have hs := h.sx_hi
  have hx : (0 : ℝ) < 2 ^ P.sx := by positivity
  have hsX : (2 : ℝ) ^ P.sX * 2 ^ P.sx = 2 ^ P.sm * 2 ^ P.se * 2 := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    congr 1
    unfold Par.sX
    omega
  have hsXc : ((2 ^ P.sX : ℝ) : ℂ) * ((2 ^ P.sx : ℝ) : ℂ) = ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.se : ℝ) : ℂ) * 2 := by exact_mod_cast hsX
  have n1 : ((2 ^ P.sX : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.sX ≠ 0)
  have n2 : ((2 ^ P.sx : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have n3 : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.sm ≠ 0)
  have n4 : ((2 ^ P.se : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 : ℝ) ^ P.se ≠ 0)
  set N1 : ℤ := (([C₁, C₂, C₃] : List Corner).map fun C : Corner =>
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2).sum with hN1
  set N2 : ℤ := (([C₁, C₂, C₃] : List Corner).map fun C : Corner =>
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1).sum with hN2
  have hcut := cut_err2 N1 N2 (m := P.sX) (by unfold Par.sX; omega)
  have hXi : Xint P td ed [C₁, C₂, C₃] p i j = ((N1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX, (N2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX) := rfl
  rw [← hXi] at hcut
  have hN : cz (N1, N2) = cz (Gint P td C₁ p i j) * cz (ed C₁.e p i ((j + C₁.rot) % P.n)) + cz (Gint P td C₂ p i j) * cz (ed C₂.e p i ((j + C₂.rot) % P.n)) +
      cz (Gint P td C₃ p i j) * cz (ed C₃.e p i ((j + C₃.rot) % P.n)) := by
    rw [hN1, hN2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    apply Complex.ext
    · simp only [cz, Complex.add_re, Complex.mul_re]
      push_cast
      ring
    · simp only [cz, Complex.add_im, Complex.mul_im]
      push_cast
      ring
  set a₁ : ℂ := cz (Gint P td C₁ p i j)
  set a₂ : ℂ := cz (Gint P td C₂ p i j)
  set a₃ : ℂ := cz (Gint P td C₃ p i j)
  set d₁ : ℂ := cz (ed C₁.e p i ((j + C₁.rot) % P.n))
  set d₂ : ℂ := cz (ed C₂.e p i ((j + C₂.rot) % P.n))
  set d₃ : ℂ := cz (ed C₃.e p i ((j + C₃.rot) % P.n))
  have e1 : (a₁ / ((2 ^ P.sm : ℝ) : ℂ) * (d₁ / ((2 ^ P.se : ℝ) : ℂ)) + a₂ / ((2 ^ P.sm : ℝ) : ℂ) * (d₂ / ((2 ^ P.se : ℝ) : ℂ)) +
      a₃ / ((2 ^ P.sm : ℝ) : ℂ) * (d₃ / ((2 ^ P.se : ℝ) : ℂ))) / 2 = cz (N1, N2) / ((2 ^ P.sX : ℝ) : ℂ) / ((2 ^ P.sx : ℝ) : ℂ) := by
    rw [hN, div_div _ ((2 ^ P.sX : ℝ) : ℂ), hsXc]
    field_simp
  rw [e1, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right hcut (by positivity)

end Round

end

end E99Hoop.PairCert
