module

public import E99Hoop.Cert.Trig

@[expose] public section

/-!
# The arcs and the offsets of `realOK` (push PAIRCERT, task F)
-/

open Real

set_option autoImplicit false
set_option maxRecDepth 4000

namespace E99Hoop.PairCert

noncomputable section

/- ### Tests of the kernel as propositions -/

theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]
theorem orB_iff {a b : Bool} : orB a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [orB]
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem allL_mem {α : Type} (f : α → Bool) : ∀ l : List α, allL f l = true → ∀ x ∈ l, f x = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    have h' : andB (f a) (allL f l) = true := h
    rw [andB_iff] at h'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h'.1
    · exact allL_mem f l h'.2 x hx

theorem lenL_eq {α : Type} : ∀ l : List α, lenL l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenL_eq l)

/- ### Bounds from a number with an error of 512 units -/

theorem lower {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : ((v - 1024 : ℕ) : ℝ) * uu ≤ c := by
  have hu := uu_pos
  rw [sub_cast]
  have h1 := (abs_le.1 h).2
  rcases le_total ((v : ℝ) - ((1024 : ℕ) : ℝ)) 0 with h2 | h2
  · rw [max_eq_right h2, zero_mul]; exact h0
  · rw [max_eq_left h2]
    push_cast
    linarith

theorem upper {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) : c ≤ ((v + 1024 : ℕ) : ℝ) * uu := by
  have hu := uu_pos
  have h1 := (abs_le.1 h).1
  push_cast
  linarith

/- ### The arc -/

theorem circR_mul {α : ℝ} (y : ℝ) : circR α * y = y / (2 * Real.sin α) := by unfold circR; ring

theorem arcOK_sound {J sa s B : ℕ} {α σ : ℝ} (hJ : J ≤ 62) (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (hσ : 0 ≤ σ)
    (hs : |(s : ℝ) * uu - σ| ≤ 512 * uu) (h : arcOK (tabAt J) J sa s B = true) :
    B + 1 ≤ 3 * 2 ^ J ∧ |π / 6 * ((B : ℝ) / 2 ^ J) - Real.arccos (circR α * σ)| ≤ π / 6 * (((1 : ℕ) : ℝ) / 2 ^ J) := by
  have hu := uu_pos
  have hu' := uu_small
  have hpi := Real.pi_pos
  obtain ⟨g1, g2⟩ := tabAt_good hJ
  obtain ⟨t, l, htl⟩ : ∃ t l, tabAt J = t :: l := by
    cases hT : tabAt J with
    | nil => rw [hT] at g2; simp at g2
    | cons t l => exact ⟨t, l, rfl⟩
  have ht : ‖cv t - zz (π / 6 / 2 ^ J)‖ ≤ 5 * uu := by rw [htl] at g1; exact g1.1
  have hn : nthL (Cs.mk 0 0) (tabAt J) 0 = t := by rw [htl]; rfl
  unfold arcOK at h
  rw [hn] at h
  set w : Cs := csGo (tabAt J) B with hwdef
  rw [andB_iff, andB_iff, orB_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : B + 1 ≤ 3 * 2 ^ J := ble_iff.1 h1
  have h2' : 2 * (sa + 1024) * ((rotC t w).c + 1024) ≤ (s - 1024) * 2 ^ 160 := ble_iff.1 h2
  clear h1 h2
  have h6 : 2 * ((sa + 1024 : ℕ) : ℝ) * (((rotC t w).c + 1024 : ℕ) : ℝ) ≤ ((s - 1024 : ℕ) : ℝ) * 2 ^ 160 := by exact_mod_cast h2'
  have h7 : 2 * (((sa + 1024 : ℕ) : ℝ) * uu) * ((((rotC t w).c + 1024 : ℕ) : ℝ) * uu) ≤ ((s - 1024 : ℕ) : ℝ) * uu := by
    calc _ = 2 * ((sa + 1024 : ℕ) : ℝ) * (((rotC t w).c + 1024 : ℕ) : ℝ) * (uu * uu) := by ring
      _ ≤ ((s - 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = ((s - 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by ring
      _ = _ := by rw [uu_mul, mul_one]
  clear h2' h6
  refine ⟨h1', ?_⟩
  have hw : ‖cv w - zz (π / 6 * (B / 2 ^ J))‖ ≤ 512 * uu := csAt_err hJ (by omega)
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  set δ : ℝ := π / 6 / 2 ^ J with hδ
  set θ : ℝ := π / 6 * ((B : ℝ) / 2 ^ J) with hθ
  have hδ0 : 0 < δ := by positivity
  have hθ0 : 0 ≤ θ := mul_nonneg (div_nonneg hpi.le (by norm_num)) (div_nonneg (Nat.cast_nonneg _) hp.le)
  have hsum : θ + δ ≤ π / 2 := by
    have e : θ + δ = π / 6 * (((B : ℝ) + 1) / 2 ^ J) := by rw [hθ, hδ]; ring
    have h4 : ((B : ℝ) + 1) / 2 ^ J ≤ 3 := by rw [div_le_iff₀ hp]; exact_mod_cast h1'
    rw [e]
    nlinarith
  have e1 : π / 6 * (((1 : ℕ) : ℝ) / 2 ^ J) = δ := by rw [hδ, Nat.cast_one]; ring
  rw [e1, circR_mul]
  have hx : 0 < 2 * Real.sin α := by linarith
  have a1 := upper ha
  have a2 := lower ha (by linarith)
  have b1 := upper hs
  have b2 := lower hs hσ
  -- the upper end
  have k1 : Real.cos (θ + δ) ≤ (((rotC t w).c + 1024 : ℕ) : ℝ) * uu := by
    have h5 := (parts_of_norm (rotC_err hδ0.le hθ0 hsum hw ht (by linarith))).1
    have h6 := (abs_le.1 h5).1
    push_cast
    linarith
  have k2 : Real.cos (θ + δ) ≤ σ / (2 * Real.sin α) := by
    rw [le_div_iff₀ hx]
    have hc : 0 ≤ Real.cos (θ + δ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hsum
    have h8 : Real.cos (θ + δ) * Real.sin α ≤ (((rotC t w).c + 1024 : ℕ) : ℝ) * uu * (((sa + 1024 : ℕ) : ℝ) * uu) :=
      mul_le_mul k1 a1 (by linarith) (by positivity)
    linarith
  have k3 : Real.arccos (σ / (2 * Real.sin α)) ≤ θ + δ := by
    have := Real.arccos_le_arccos k2
    rwa [Real.arccos_cos (by linarith) (by linarith)] at this
  -- the lower end
  have k4 : θ - δ ≤ Real.arccos (σ / (2 * Real.sin α)) := by
    rcases h3 with h3 | h3
    · have hB : B = 0 := Nat.eq_of_beq_eq_true h3
      have : θ = 0 := by rw [hθ, hB]; simp
      linarith [Real.arccos_nonneg (σ / (2 * Real.sin α))]
    · rcases Nat.eq_zero_or_pos B with hB | hB
      · have : θ = 0 := by rw [hθ, hB]; simp
        linarith [Real.arccos_nonneg (σ / (2 * Real.sin α))]
      have h3' : (s + 1024) * 2 ^ 160 ≤ 2 * (sa - 1024) * ((w.c * t.c + w.s * t.s) >>> 160 - 1024) := ble_iff.1 h3
      clear h3
      set X : ℕ := (w.c * t.c + w.s * t.s) >>> 160
      have h6 : ((s + 1024 : ℕ) : ℝ) * 2 ^ 160 ≤ 2 * ((sa - 1024 : ℕ) : ℝ) * ((X - 1024 : ℕ) : ℝ) := by exact_mod_cast h3'
      clear h3'
      have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have hd : 0 ≤ θ - δ := by
        have e : θ - δ = π / 6 * (((B : ℝ) - 1) / 2 ^ J) := by rw [hθ, hδ]; ring
        rw [e]
        have : 0 ≤ (B : ℝ) - 1 := by linarith
        positivity
      have hc : 0 ≤ Real.cos (θ - δ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have m1 : ‖(starRingEnd ℂ) (cv t) - zz (-δ)‖ ≤ 5 * uu := by
        have e : (starRingEnd ℂ) (cv t) - zz (-δ) = (starRingEnd ℂ) (cv t - zz δ) := by
          rw [map_sub]
          congr 1
          apply Complex.ext <;> simp [zz]
        rw [e, Complex.norm_conj]
        exact ht
      have m2 := mul_err (norm_zz θ) (norm_zz (-δ)) hw m1
      rw [zz_mul, ← sub_eq_add_neg] at m2
      have m3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m2)).2
      have e2 : (cv w * (starRingEnd ℂ) (cv t) - zz (θ - δ)).re = ((w.c * t.c + w.s * t.s : ℕ) : ℝ) * uu * uu - Real.cos (θ - δ) := by
        simp only [cv, zz, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        push_cast
        ring
      rw [e2] at m3
      have m4 := (shift_err (w.c * t.c + w.s * t.s)).2
      have m5 : (X : ℝ) * uu ≤ Real.cos (θ - δ) + 1024 * uu := by nlinarith
      have m6 : ((X - 1024 : ℕ) : ℝ) * uu ≤ Real.cos (θ - δ) := by
        rw [sub_cast]
        rcases le_total ((X : ℝ) - ((1024 : ℕ) : ℝ)) 0 with h2 | h2
        · rw [max_eq_right h2, zero_mul]; exact hc
        · rw [max_eq_left h2]
          push_cast
          linarith
      have h7 : ((s + 1024 : ℕ) : ℝ) * uu ≤ 2 * (((sa - 1024 : ℕ) : ℝ) * uu) * (((X - 1024 : ℕ) : ℝ) * uu) := by
        calc _ = ((s + 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by rw [uu_mul, mul_one]
          _ = ((s + 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := by ring
          _ ≤ 2 * ((sa - 1024 : ℕ) : ℝ) * ((X - 1024 : ℕ) : ℝ) * (uu * uu) := mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = _ := by ring
      have h8 : ((X - 1024 : ℕ) : ℝ) * uu * (((sa - 1024 : ℕ) : ℝ) * uu) ≤ Real.cos (θ - δ) * Real.sin α := mul_le_mul m6 a2 (mul_nonneg (Nat.cast_nonneg _) hu.le) hc
      have k5 : σ / (2 * Real.sin α) ≤ Real.cos (θ - δ) := by
        rw [div_le_iff₀ hx]
        linarith
      have := Real.arccos_le_arccos k5
      rwa [Real.arccos_cos hd (by linarith)] at this
  rw [abs_le]
  constructor <;> linarith

/- ### The offsets -/

theorem pi_sqrt3_hi : π * √3 ≤ 7952612221854180428175495718487124770627693971165 * uu := by
  have h1 : √3 ≤ 7952612221854180428175495718487124770627693971165 / 2 ^ 160 / 3.14159265358979323847 := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  calc π * √3 ≤ 3.14159265358979323847 * (7952612221854180428175495718487124770627693971165 / 2 ^ 160 / 3.14159265358979323847) :=
        mul_le_mul Real.pi_lt_d20.le h1 (Real.sqrt_nonneg 3) (by norm_num)
    _ = _ := by unfold uu; field_simp

theorem pi_sqrt3_lo : 7952612221854180428150181767575102502413253143225 * uu ≤ π * √3 := by
  have h1 : 7952612221854180428150181767575102502413253143225 / 2 ^ 160 / 3.14159265358979323846 ≤ √3 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  calc _ = 3.14159265358979323846 * (7952612221854180428150181767575102502413253143225 / 2 ^ 160 / 3.14159265358979323846) := by unfold uu; field_simp
    _ ≤ π * √3 := mul_le_mul Real.pi_gt_d20.le h1 (by positivity) Real.pi_pos.le

theorem offVal (q c : ℝ) {α : ℝ} (h : 0 < Real.sin α) : q * (4 * π * circR α / √3 / 8) * c = q * (π * √3) * c / (12 * Real.sin α) := by
  have h3 : 0 < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : 1 / √3 = √3 / 3 := by rw [div_eq_div_iff h3.ne' (by norm_num)]; linarith
  have e2 : q * (4 * π * circR α / √3 / 8) * c = q * (4 * π * (1 / (2 * Real.sin α)) * (1 / √3) / 8) * c := by unfold circR; ring
  rw [e2, e]
  field_simp
  ring

theorem offNum_sound {q sa x v : ℕ} {α c : ℝ} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (hc : 0 ≤ c)
    (hv : |(v : ℝ) * uu - c| ≤ 512 * uu) (h : offNum q sa x v = true) : |(x : ℝ) - q * (4 * π * circR α / √3 / 8) * c| ≤ 1 := by
  have hu := uu_pos
  have a1 := upper ha
  have a2 := lower ha (by linarith)
  have b1 := upper hv
  have b2 := lower hv hc
  have hP := pi_sqrt3_hi
  have hQ := pi_sqrt3_lo
  unfold offNum at h
  rw [andB_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : q * 7952612221854180428175495718487124770627693971165 * (v + 1024) ≤ 12 * (x + 1) * (sa - 1024) * 2 ^ 160 := ble_iff.1 h1
  have h2' : 12 * (x - 1) * (sa + 1024) * 2 ^ 160 ≤ q * 7952612221854180428150181767575102502413253143225 * (v - 1024) := ble_iff.1 h2
  clear h1 h2
  have hs0 : 0 < Real.sin α := by linarith
  rw [offVal q c hs0]
  have g1 : (q : ℝ) * 7952612221854180428175495718487124770627693971165 * ((v + 1024 : ℕ) : ℝ) ≤ 12 * ((x : ℝ) + 1) * ((sa - 1024 : ℕ) : ℝ) * 2 ^ 160 := by exact_mod_cast h1'
  have g2 : 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * 2 ^ 160 ≤ (q : ℝ) * 7952612221854180428150181767575102502413253143225 * ((v - 1024 : ℕ) : ℝ) := by exact_mod_cast h2'
  clear h1' h2'
  generalize (7952612221854180428175495718487124770627693971165 : ℝ) = Ph at *
  generalize (7952612221854180428150181767575102502413253143225 : ℝ) = Pl at *
  have hps : 0 < π * √3 := by positivity
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  rw [abs_le]
  constructor
  · have k1 : (q : ℝ) * (π * √3) * c / (12 * Real.sin α) ≤ x + 1 := by
      rw [div_le_iff₀ (by positivity)]
      calc (q : ℝ) * (π * √3) * c ≤ q * (Ph * uu) * (((v + 1024 : ℕ) : ℝ) * uu) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP hq) b1 hc (mul_nonneg hq (hps.le.trans hP))
        _ = q * Ph * ((v + 1024 : ℕ) : ℝ) * (uu * uu) := by ring
        _ ≤ 12 * ((x : ℝ) + 1) * ((sa - 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := mul_le_mul_of_nonneg_right g1 (by positivity)
        _ = 12 * ((x : ℝ) + 1) * (((sa - 1024 : ℕ) : ℝ) * uu) * (uu * 2 ^ 160) := by ring
        _ = 12 * ((x : ℝ) + 1) * (((sa - 1024 : ℕ) : ℝ) * uu) := by rw [uu_mul, mul_one]
        _ ≤ 12 * ((x : ℝ) + 1) * Real.sin α := mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
    linarith
  · have k0 : (x : ℝ) - 1 ≤ ((x - 1 : ℕ) : ℝ) := by rw [sub_cast]; simp
    have k1 : ((x - 1 : ℕ) : ℝ) ≤ (q : ℝ) * (π * √3) * c / (12 * Real.sin α) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((x - 1 : ℕ) : ℝ) * (12 * Real.sin α) ≤ ((x - 1 : ℕ) : ℝ) * (12 * (((sa + 1024 : ℕ) : ℝ) * uu)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (by norm_num)) (Nat.cast_nonneg _)
        _ = 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * uu * (uu * 2 ^ 160) := by rw [uu_mul]; ring
        _ = 12 * ((x - 1 : ℕ) : ℝ) * ((sa + 1024 : ℕ) : ℝ) * 2 ^ 160 * (uu * uu) := by ring
        _ ≤ (q : ℝ) * Pl * ((v - 1024 : ℕ) : ℝ) * (uu * uu) := mul_le_mul_of_nonneg_right g2 (by positivity)
        _ = q * (Pl * uu) * (((v - 1024 : ℕ) : ℝ) * uu) := by ring
        _ ≤ q * (π * √3) * c := mul_le_mul (mul_le_mul_of_nonneg_left hQ hq) b2 (mul_nonneg (Nat.cast_nonneg _) hu.le) (mul_nonneg hq hps.le)
    linarith

theorem offOK_sound {P : Par} {st sa : ℕ} {α : ℝ} {o : Off} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu)
    (h : offOK (Nat.pow 2 (Nat.add P.su 1)) st sa o = true) : OffOK P (circR α) o ∧ o.f ≤ st := by
  unfold offOK at h
  rw [andB_iff, andB_iff, andB_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : o.f ≤ 3145728 := ble_iff.1 h2
  obtain ⟨e1, e2⟩ := parts_of_norm (csU_err hf)
  have hpi := Real.pi_pos
  have g0 : 0 ≤ ang o.f := by unfold ang; positivity
  have g1 : ang o.f ≤ π / 2 := by
    have : (o.f : ℝ) ≤ 3145728 := by exact_mod_cast hf
    unfold ang
    have h5 : (o.f : ℝ) / 2 ^ 20 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    nlinarith
  have c0 : 0 ≤ Real.cos (ang o.f) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) g1
  have s0 : 0 ≤ Real.sin (ang o.f) := Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith)
  have hq : ((Nat.pow 2 (Nat.add P.su 1) : ℕ) : ℝ) = 2 ^ (P.su + 1) := by
    have : Nat.pow 2 (Nat.add P.su 1) = 2 ^ (P.su + 1) := rfl
    rw [this]
    push_cast
    rfl
  have r1 := offNum_sound hα ha c0 e1 h3
  have r2 := offNum_sound hα ha s0 e2 h4
  rw [hq] at r1 r2
  exact ⟨⟨r1, r2⟩, ble_iff.1 h1⟩

end

end E99Hoop.PairCert
