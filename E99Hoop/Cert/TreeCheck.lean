module

public import E99Hoop.Cert.TreeLoss
public import E99Hoop.Cert.Spec2

@[expose] public section

/-!
# The tree check is right (push PAIRCERT, task J)

`slabOK_sound`: a slab that `slabOK` accepts has a tree in the sense of `Tree.OK`; `tipOK_sound`: the claims at the unit triangle; `certificate_of_slabs`: 32 slabs and the
unit triangle give `Certificate`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

variable {K : LConst} {C : StepConst}

/- ### `boundA` -/

theorem ang_le_iff {x y : ℕ} : ang x ≤ ang y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hn
    have h1 : (y : ℝ) < x := by exact_mod_cast not_le.1 hn
    have h2 : ang y < ang x := by
      unfold ang
      have := Real.pi_pos
      gcongr
    linarith
  · exact ang_le x y

/-- What `insideB` says. -/
structure InB (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ) : Prop where
  a : a₀ < a₁
  u : u₀ < u₁
  v : v₀ < v₁
  s : 3 * a₁ + u₁ + v₁ ≤ 3145728
  au : a₀ + u₁ < 2097152
  av : a₀ + v₁ < 2097152

theorem insideB_ok {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : insideB a₀ a₁ u₀ u₁ v₀ v₁ = true) : InB a₀ a₁ u₀ u₁ v₀ v₁ := by
  unfold insideB at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  exact ⟨ble_iff.1 h1, ble_iff.1 h2, ble_iff.1 h3, ble_iff.1 h4, ble_iff.1 h5, ble_iff.1 h6⟩

theorem Up.cast {x y : ℕ} {a : ℝ} (h : Up x a) (e : y = x) : Up y a := by rw [e]; exact h

theorem nat_perm (a b c d : ℕ) : Nat.add a (Nat.add (Nat.add b c) d) = Nat.add (Nat.add (Nat.add a b) c) d := by
  change a + (b + c + d) = a + b + c + d
  omega

theorem bA_up (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : InB a₀ a₁ u₀ u₁ v₀ v₁)
    (g1 : 1 ≤ cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) u₁)))) (g2 : 1 ≤ cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) v₁)))) :
    Up (bA K a₀ a₁ u₀ u₁ v₀ v₁) (boundA C (π / 6 + ang a₀) (π / 6 + ang a₁) (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁)) := by
  obtain ⟨ha, hu, hv, hs, hau, hav⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨hsL, hsL1⟩ := saN_ok (a := a₀) (by omega)
  have hR := RN_up (a := a₀) (by omega)
  have q1 : π / 6 + ang a₀ + ang u₁ = ang (Nat.add (Nat.add 1048576 a₀) u₁) := by
    have := ang_plus (1048576 + a₀) u₁
    rw [ang_plus 1048576 a₀, ang_30] at this
    exact this.symm
  have q2 : π / 6 + ang a₀ + ang v₁ = ang (Nat.add (Nat.add 1048576 a₀) v₁) := by
    have := ang_plus (1048576 + a₀) v₁
    rw [ang_plus 1048576 a₀, ang_30] at this
    exact this.symm
  have q3 : ang u₁ + ang v₁ = ang (Nat.add u₁ v₁) := (ang_plus u₁ v₁).symm
  have q4 : ang u₀ + ang v₀ = ang (Nat.add u₀ v₀) := (ang_plus u₀ v₀).symm
  have q5 : π / 6 + ang a₁ + ang (Nat.add u₁ v₁) = ang (Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁)) := by
    have := ang_plus (1048576 + a₁) (u₁ + v₁)
    rw [ang_plus 1048576, ang_30] at this
    exact this.symm
  have q6 : ∀ s : ℕ, 2 * (π / 6 + ang a₀) + ang s = ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s) := by
    intro s
    have := ang_plus (2 * 1048576 + 2 * a₀) s
    rw [ang_plus (2 * 1048576), ang_two, ang_two, ang_30] at this
    rw [mul_add]
    exact this.symm
  have q7 : 2 * (π / 6 + ang a₁) + ang (Nat.add u₁ v₁) = ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) (Nat.add u₁ v₁)) := by
    have := ang_plus (2 * 1048576 + 2 * a₁) (u₁ + v₁)
    rw [ang_plus (2 * 1048576), ang_two, ang_two, ang_30] at this
    rw [mul_add]
    exact this.symm
  have q8 : π / 6 + ang a₀ + ang (Nat.add u₀ v₀) = ang (Nat.add (Nat.add 1048576 a₀) (Nat.add u₀ v₀)) := by
    have := ang_plus (1048576 + a₀) (u₀ + v₀)
    rw [ang_plus 1048576, ang_30] at this
    exact this.symm
  have e1 : Nat.add u₀ v₀ = u₀ + v₀ := rfl
  have e2 : Nat.add u₁ v₁ = u₁ + v₁ := rfl
  have b0 : Nat.add (Nat.add 1048576 a₀) (Nat.add u₀ v₀) ≤ Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁) := by
    change 1048576 + a₀ + (u₀ + v₀) ≤ 1048576 + a₁ + (u₁ + v₁); omega
  have b1 : Nat.add (Nat.add 1048576 a₁) (Nat.add u₁ v₁) ≤ 6291456 := by change 1048576 + a₁ + (u₁ + v₁) ≤ 6291456; omega
  have b2 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) (Nat.add u₀ v₀) ≤ 6291456 := by change 2097152 + 2 * a₀ + (u₀ + v₀) ≤ 6291456; omega
  have b3 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) (Nat.add u₁ v₁) ≤ 6291456 := by change 2097152 + 2 * a₀ + (u₁ + v₁) ≤ 6291456; omega
  have b4 : Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) (Nat.add u₁ v₁) ≤ 6291456 := by change 2097152 + 2 * a₁ + (u₁ + v₁) ≤ 6291456; omega
  have b5 : Nat.add u₁ v₁ ≤ 3145728 := by change u₁ + v₁ ≤ 3145728; omega
  have b6 : Nat.add (Nat.add 1048576 a₀) u₁ ≤ 6291456 := by change 1048576 + a₀ + u₁ ≤ 6291456; omega
  have b7 : Nat.add (Nat.add 1048576 a₀) v₁ ≤ 6291456 := by change 1048576 + a₀ + v₁ ≤ 6291456; omega
  have hC0 : Up (cU (Nat.add 1048576 a₀)) (Real.cos (π / 6 + ang a₀)) := by
    have h1 : Nat.add 1048576 a₀ ≤ 3145728 := by change 1048576 + a₀ ≤ 3145728; omega
    have h2 : π / 6 + ang a₀ = ang (Nat.add 1048576 a₀) := by
      have := ang_plus 1048576 a₀
      rw [ang_30] at this
      exact this.symm
    have := cU_up (x := Nat.add 1048576 a₀) (h1.trans (by norm_num))
    rw [max_eq_right (cos_nn h1)] at this
    rwa [h2]
  have hsu := sU_up (x := u₁) (by omega)
  have hsv := sU_up (x := v₁) (by omega)
  have hss := sU_up (x := Nat.add u₁ v₁) (b5.trans (by norm_num))
  have hc1 := ovN_up (sU_up b6) hsL hsL1
  have hc2 := ovN_up (sU_up b7) hsL hsL1
  rw [← circR_mul] at hc1 hc2
  have hR2 := hR.mul hR
  have hR3 := hR2.mul hR
  have hH1 := (hR2.nat 2).mul hsu
  have hH2 := (hR2.nat 2).mul hsv
  have hk1 := ((hR3.nat 8).mul hC0).mul hsu
  have hk2 := ((hR3.nat 8).mul hC0).mul hsv
  have hmin : min (ang (Nat.add u₁ v₁)) (π / 2) = ang (Nat.add u₁ v₁) := min_eq_left (by rw [← ang_90]; exact ang_le _ _ b5)
  set s0 : ℕ := Nat.add u₀ v₀
  set s1 : ℕ := Nat.add u₁ v₁
  set R : ℝ := circR (π / 6 + ang a₀)
  set C0 : ℝ := Real.cos (π / 6 + ang a₀)
  set x : ℕ := Nat.add (Nat.add 1048576 a₁) s1
  set f0 : ℕ := Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s0
  set f1 : ℕ := Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s1
  have hc3 : Up (ifN (andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1)) (RN a₀) (ovN (saN a₀) (maxN (sU f0) (sU f1))))
      (R * (if ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1 then 1 else max (Real.sin (ang f0)) (Real.sin (ang f1)))) := by
    have hi : (ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1) ↔ andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1) = true := by
      rw [andB_iff, ble_iff, ble_iff, ← ang_90, ang_le_iff, ang_le_iff]
    by_cases hb : andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1) = true
    · rw [ifN_true hb, if_pos (hi.2 hb), mul_one]
      exact hR
    · rw [ifN_false hb, if_neg fun h => hb (hi.1 h)]
      have := ovN_up ((sU_up b2).max (sU_up b3)) hsL hsL1
      rwa [← circR_mul] at this
  have hP : Up (Nat.add (ifN (Nat.ble x 3145728) (sU x) DD) (mulN (mulN (Nat.mul 2 (mulN (RN a₀) (RN a₀))) (cU (Nat.add 1048576 a₀))) (sU s1)))
      ((if ang x ≤ π / 2 then Real.sin (ang x) else 1) + 2 * R ^ 2 * C0 * Real.sin (ang s1)) := by
    have h1 : Up (ifN (Nat.ble x 3145728) (sU x) DD) (if ang x ≤ π / 2 then Real.sin (ang x) else 1) := by
      have hi : ang x ≤ π / 2 ↔ Nat.ble x 3145728 = true := by rw [ble_iff, ← ang_90, ang_le_iff]
      by_cases hb : Nat.ble x 3145728 = true
      · rw [ifN_true hb, if_pos (hi.2 hb)]
        exact sU_up b1
      · rw [ifN_false hb, if_neg fun h => hb (hi.1 h)]
        exact up_one
    have h2 := h1.add (((hR2.nat 2).mul hC0).mul hss)
    have e : ((2 : ℕ) : ℝ) * (R * R) * C0 * Real.sin (ang s1) = 2 * R ^ 2 * C0 * Real.sin (ang s1) := by push_cast; ring
    rw [e] at h2
    exact h2
  have hq := ((hR3.nat 4).mul (up_one.add (hC0.mul hC0))).mul hss
  have eq1 : ((4 : ℕ) : ℝ) * (R * R * R) * (1 + C0 * C0) * Real.sin (ang s1) = 4 * R ^ 3 * (1 + C0 ^ 2) * Real.sin (ang s1) := by push_cast; ring
  rw [eq1] at hq
  set y0 : ℕ := Nat.add (Nat.add 1048576 a₀) s0
  set qn : ℕ := mulN (mulN (Nat.mul 4 (mulN (mulN (RN a₀) (RN a₀)) (RN a₀))) (Nat.add DD (mulN (cU (Nat.add 1048576 a₀)) (cU (Nat.add 1048576 a₀))))) (sU s1)
  set qr : ℝ := 4 * R ^ 3 * (1 + C0 ^ 2) * Real.sin (ang s1)
  have hQ : Up (maxN (cU y0) (ifN (Nat.ble x 3145728) (Nat.sub qn (loN (Cs.c (csU x)))) (Nat.add qn (cM x)))) (max (Real.cos (ang y0)) (qr - Real.cos (ang x))) := by
    have h1 := cU_up (x := y0) (b0.trans b1)
    by_cases hb : Nat.ble x 3145728 = true
    · have hx : x ≤ 3145728 := ble_iff.1 hb
      rw [ifN_true hb]
      refine (h1.max (hq.sub (lw_loN (csU_c hx) (cos_nn hx)))).le ?_ (max_le_max (le_max_right _ _) (le_max_right _ _))
      exact le_max_of_le_left (cos_nn (b0.trans hx))
    · have hx : 3145728 ≤ x := le_of_not_ge fun h' => hb (ble_iff.2 h')
      rw [ifN_false hb]
      have hcx := cos_np hx b1
      refine (h1.max (hq.add (cM_up b1))).le ?_ (max_le_max (le_max_right _ _) ?_)
      · exact le_max_of_le_right (by linarith [hq.1])
      · linarith [le_max_right 0 (-Real.cos (ang x))]
  have hL := lC_up hK hc3 hP hQ
  have hS1 := sC_up hK hc1 hH1 hk1 hc2 hH2 hk2 g1
  have hS2 := sC_up hK hc2 hH2 hk2 hc1 hH1 hk1 g2
  have hT := (((hk1.mul hc2).add ((hH1.mul hH2).nat 2)).add (hc1.mul hk2)).nat 2
  have hU := (((hH1.mul hc2).add (hc1.mul hH2)).nat 8).mul (cM_up b4)
  have key := ((hL.add hS1).add hS2).add (hT.add hU)
  have r1 : ∀ z : ℝ, ((2 : ℕ) : ℝ) * (R * R) * z = 2 * R ^ 2 * z := fun z => by push_cast; ring
  have r2 : ∀ z : ℝ, ((8 : ℕ) : ℝ) * (R * R * R) * C0 * z = 8 * R ^ 3 * C0 * z := fun z => by push_cast; ring
  rw [r1, r1, r2, r2] at key
  have fin : boundA C (π / 6 + ang a₀) (π / 6 + ang a₁) (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁) =
      longCost C (R * (if ang f0 ≤ π / 2 ∧ π / 2 ≤ ang f1 then 1 else max (Real.sin (ang f0)) (Real.sin (ang f1))))
          ((if ang x ≤ π / 2 then Real.sin (ang x) else 1) + 2 * R ^ 2 * C0 * Real.sin (ang s1)) (max (Real.cos (ang y0)) (qr - Real.cos (ang x))) +
        sideCost C (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁))) (2 * R ^ 2 * Real.sin (ang u₁)) (8 * R ^ 3 * C0 * Real.sin (ang u₁))
          (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) (2 * R ^ 2 * Real.sin (ang v₁)) (8 * R ^ 3 * C0 * Real.sin (ang v₁)) +
        sideCost C (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) (2 * R ^ 2 * Real.sin (ang v₁)) (8 * R ^ 3 * C0 * Real.sin (ang v₁))
          (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁))) (2 * R ^ 2 * Real.sin (ang u₁)) (8 * R ^ 3 * C0 * Real.sin (ang u₁)) +
        (((2 : ℕ) : ℝ) * (8 * R ^ 3 * C0 * Real.sin (ang u₁) * (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) +
            ((2 : ℕ) : ℝ) * (2 * R ^ 2 * Real.sin (ang u₁) * (2 * R ^ 2 * Real.sin (ang v₁))) +
              R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁)) * (8 * R ^ 3 * C0 * Real.sin (ang v₁))) +
          ((8 : ℕ) : ℝ) * (2 * R ^ 2 * Real.sin (ang u₁) * (R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) v₁))) +
              R * Real.sin (ang (Nat.add (Nat.add 1048576 a₀) u₁)) * (2 * R ^ 2 * Real.sin (ang v₁))) *
            max 0 (-Real.cos (ang (Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) s1)))) := by
    unfold boundA
    simp only
    rw [q3, q4, hmin, q1, q2, q5, q6, q6, q7, q8]
    push_cast
    ring
  rw [fin]
  refine key.cast ?_
  unfold bA bA1 bA2
  simp only [letN_eq]
  exact nat_perm _ _ _ _

/- ### The losses -/

theorem p2_ge : π ^ 2 * 2 ^ 100 ≤ 12511209943056100012309160619613 := by
  have h : π ^ 2 ≤ 3.14159265358979323847 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  calc π ^ 2 * 2 ^ 100 ≤ 3.14159265358979323847 ^ 2 * 2 ^ 100 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by norm_num

theorem sqN_ok {x M : ℕ} {r : ℝ} (h : Up M r) : ang x ^ 2 / 8 * r ≤ ((sqN x M : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M) (Nat.mul 288 (Nat.pow 2 180)) (by decide)
  have e1 : ((Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M : ℕ) : ℝ) = (x : ℝ) * x * 12511209943056100012309160619613 * M := by
    have : Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M = x * x * 12511209943056100012309160619613 * M := rfl
    rw [this]; push_cast; rfl
  have e2 : ((Nat.mul 288 (Nat.pow 2 180) : ℕ) : ℝ) = 288 * 2 ^ 180 := by
    have : Nat.mul 288 (Nat.pow 2 180) = 288 * 2 ^ 180 := rfl
    rw [this]; norm_num
  rw [e1, e2] at h1
  have h2 : r * 2 ^ 100 ≤ M := h.2
  have h3 := p2_ge
  have hr := h.1
  have h4 : π ^ 2 * 2 ^ 100 * (r * 2 ^ 100) ≤ 12511209943056100012309160619613 * M := mul_le_mul h3 h2 (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  calc ang x ^ 2 / 8 * r * 2 ^ 60 * (288 * 2 ^ 180) = (x : ℝ) * x * (π ^ 2 * 2 ^ 100 * (r * 2 ^ 100)) := by unfold ang; ring
    _ ≤ (x : ℝ) * x * (12511209943056100012309160619613 * M) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem faceN_up (hK : K.Is C) {a₀ a₁ : ℕ} (h0 : a₀ ≤ 1048576) (h1 : a₁ ≤ 1048576) (g0 : a₀ = 0 ∨ 1 ≤ cosq (RN a₀)) (g1 : 1 ≤ cosq (RN a₁)) (u₀ u₁ v₀ v₁ : ℕ) :
    Up (faceN K a₀ a₁) (Box.faceB C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩) := (bB_up hK h0 g0).max (bB_up hK h1 (Or.inr g1))

/- ### The search tree -/

/-- Every node satisfies `p`. -/
def BstAll (p : ℕ → ℕ → ℕ → ℕ → Prop) : Bst → Prop
  | .nil => True
  | .node _ a u v m l r => p a u v m ∧ BstAll p l ∧ BstAll p r

theorem insB_all {p : ℕ → ℕ → ℕ → ℕ → Prop} {h a u v m : ℕ} (hp : p a u v m) : ∀ t : Bst, BstAll p t → BstAll p (insB h a u v m t)
  | .nil, _ => ⟨hp, trivial, trivial⟩
  | .node h' a' u' v' m' l r, ht => by
    have e : insB h a u v m (Bst.node h' a' u' v' m' l r) =
        @Bool.rec (fun _ => Bst) (Bst.node h' a' u' v' m' l (insB h a u v m r)) (Bst.node h' a' u' v' m' (insB h a u v m l) r) (Nat.ble h h') := rfl
    rw [e]
    cases Nat.ble h h'
    · exact ⟨ht.1, ht.2.1, insB_all hp r ht.2.2⟩
    · exact ⟨ht.1, insB_all hp l ht.2.1, ht.2.2⟩

theorem findB_ok {p : ℕ → ℕ → ℕ → ℕ → Prop} {h a u v m : ℕ} : ∀ t : Bst, BstAll p t → findB t h a u v m = true → ∃ m' : ℕ, m ≤ m' ∧ p a u v m'
  | .nil, _, hf => absurd (show false = true from hf) Bool.false_ne_true
  | .node h' a' u' v' m' l r, ht, hf => by
    have e : findB (.node h' a' u' v' m' l r) h a u v m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (findB r h a u v m) (findB l h a u v m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.beq u u')) (andB (Nat.beq v v') (Nat.ble m m'))) (findB l h a u v m)) (Nat.beq h h') := rfl
    rw [e] at hf
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findB_ok r ht.2.2 hf
      · rw [h2] at hf
        exact findB_ok l ht.2.1 hf
    · rw [h1] at hf
      have hf' : orB (andB (andB (Nat.beq a a') (Nat.beq u u')) (andB (Nat.beq v v') (Nat.ble m m'))) (findB l h a u v m) = true := hf
      rw [orB_iff, andB_iff, andB_iff, andB_iff] at hf'
      rcases hf' with ⟨⟨k1, k2⟩, k3, k4⟩ | hl
      · refine ⟨m', ble_iff.1 k4, ?_⟩
        rw [Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, Nat.eq_of_beq_eq_true k3]
        exact ht.1
      · exact findB_ok l ht.2.1 hl

theorem insShapes_all {p : ℕ → ℕ → ℕ → ℕ → Prop} {t : Bst} {a : ℕ} (ht : BstAll p t) :
    ∀ (l : List Shape) (ms : List ℕ), (∀ s ∈ List.zipWith (fun (s : Shape) (m : ℕ) => (⟨a, s.b1, s.b2, m⟩ : Sh)) l ms, p s.a s.u s.v s.m) → BstAll p (insShapes a l ms t)
  | [], _, _ => ht
  | _ :: _, [], _ => ht
  | s :: l, m :: ms, h => by
    rw [List.zipWith_cons_cons] at h
    have h1 := h _ List.mem_cons_self
    have h2 := insB_all (h := hashN a s.b1 s.b2) h1 _ (insShapes_all ht l ms fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    have e : insShapes a (s :: l) (m :: ms) t = letN (hashN a s.b1 s.b2) (fun h : ℕ => insB h a s.b1 s.b2 m (insShapes a l ms t)) := rfl
    rw [e, letN_eq]
    exact h2

/-- All shapes of a list of groups are certified. -/
def Certified (cl : ℕ → ℕ → ℕ → ℝ → Prop) (gl : List GM) : Prop := ∀ p ∈ gl, ∀ s ∈ shs p.g p.ms, cl s.a s.u s.v ((s.m : ℝ) / 2 ^ 60)

theorem insGroups_all {cl : ℕ → ℕ → ℕ → ℝ → Prop} : ∀ gl : List GM, Certified cl gl → BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) (insGroups gl)
  | [], _ => trivial
  | p :: gl, h => insShapes_all (insGroups_all gl fun q hq => h q (List.mem_cons_of_mem _ hq)) p.g.shapes p.ms (h p List.mem_cons_self)

/- ### The tree -/

/-- A claim with a smaller margin is easier. -/
def Mono (cl : ℕ → ℕ → ℕ → ℝ → Prop) : Prop := ∀ (a u v : ℕ) (m m' : ℝ), m' ≤ m → cl a u v m → cl a u v m'

section tree

variable {cl : ℕ → ℕ → ℕ → ℝ → Prop} {S : Bst} {w : ℕ}

theorem hasB_ok (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a u v m : ℕ} (h : hasB S a u v m = true) {x : ℝ} (hx : x ≤ (m : ℝ) / 2 ^ 60) : cl a u v x := by
  unfold hasB at h
  rw [letN_eq] at h
  obtain ⟨m', h1, h2⟩ := findB_ok S hS h
  have h3 : (m : ℝ) ≤ m' := by exact_mod_cast h1
  exact hcl a u v _ _ (hx.trans (div_le_div_of_nonneg_right h3 (by positivity))) h2

/-- The box and its losses. -/
theorem withLoss_ok (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → ℕ → ℕ → Bool} (h : withLoss K a₀ a₁ u₀ u₁ v₀ v₁ f = true) :
    Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ∧ ∃ A U V : ℕ, f A U V = true ∧ Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (A : ℝ) / 2 ^ 60 ∧
      Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (U : ℝ) / 2 ^ 60 ∧ Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (V : ℝ) / 2 ^ 60 := by
  unfold withLoss at h
  simp only [letN_eq] at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hin := insideB_ok h1
  unfold guardN at h2
  rw [andB_iff, andB_iff, andB_iff, orB_iff] at h2
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h2
  have hbox : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    obtain ⟨ha, hu, hv, hs, hau, hav⟩ := hin
    refine ⟨ha, hu, hv, ?_, ?_, ?_⟩ <;> norm_num <;> assumption
  have hA := bA_up hK hin (ble_iff.1 k3) (ble_iff.1 k4)
  have hF := faceN_up hK (by have := hin.s; have := hin.a; omega) (by have := hin.s; omega) (k1.imp Nat.eq_of_beq_eq_true ble_iff.1) (ble_iff.1 k2) u₀ u₁ v₀ v₁
  exact ⟨hbox, _, _, _, h3, sqN_ok hA, sqN_ok hF, sqN_ok hF⟩

theorem leafB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : leafB K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Tree.OK cl C w .leaf ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hK h
  simp only [letN_eq, andB_iff] at hf
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := hf
  have hsum : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ ((Nat.add (Nat.add A U) V : ℕ) : ℝ) / 2 ^ 60 := by
    have e : ((Nat.add (Nat.add A U) V : ℕ) : ℝ) = A + U + V := by
      have : Nat.add (Nat.add A U) V = A + U + V := rfl
      rw [this]; push_cast; rfl
    rw [e, add_div, add_div]
    linarith
  refine ⟨hin, ?_⟩
  intro a ha u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
  rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hasB_ok hcl hS (by assumption) hsum

theorem zeroB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : zeroB K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Tree.OK cl C w .zero ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
  unfold zeroB at h
  rw [andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨z1, z2, z3⟩, h⟩ := h
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hK h
  simp only [andB_iff] at hf
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7⟩ := hf
  have m4 : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → 4 * x ≤ ((Nat.mul 4 n : ℕ) : ℝ) / 2 ^ 60 := by
    intro n x hx
    have e : ((Nat.mul 4 n : ℕ) : ℝ) = 4 * n := by
      have : Nat.mul 4 n = 4 * n := rfl
      rw [this]; push_cast; rfl
    rw [e, mul_div_assoc]
    linarith
  have pl : ∀ (n k : ℕ) (x y : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → y ≤ (k : ℝ) / 2 ^ 60 → x + y ≤ ((Nat.add n k : ℕ) : ℝ) / 2 ^ 60 := by
    intro n k x y hx hy
    have e : ((Nat.add n k : ℕ) : ℝ) = n + k := Nat.cast_add n k
    rw [e, add_div]
    linarith
  refine ⟨hin, Nat.eq_of_beq_eq_true z1, Nat.eq_of_beq_eq_true z2, Nat.eq_of_beq_eq_true z3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasB_ok hcl hS c1 (m4 _ _ hA)
  · exact hasB_ok hcl hS c2 (m4 _ _ hU)
  · exact hasB_ok hcl hS c3 (m4 _ _ hV)
  · exact hasB_ok hcl hS c4 (m4 _ _ (pl _ _ _ _ hA hU))
  · exact hasB_ok hcl hS c5 (m4 _ _ (pl _ _ _ _ hA hV))
  · exact hasB_ok hcl hS c6 (m4 _ _ (pl _ _ _ _ hU hV))
  · exact hasB_ok hcl hS c7 (m4 _ _ (pl _ _ _ _ (pl _ _ _ _ hA hU) hV))

theorem treeB_ok (hK : K.Is C) (hcl : Mono cl) (hS : BstAll (fun a u v m => cl a u v ((m : ℝ) / 2 ^ 60)) S) :
    ∀ (T : CT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), treeB K w S T a₀ a₁ u₀ u₁ v₀ v₁ = true → ∃ T' : Tree, T'.OK cl C w ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩
  | .o, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : outB a₀ u₀ v₀ v₁ = true := h
    unfold outB at h'
    rw [orB_iff, andB_iff, andB_iff] at h'
    refine ⟨.out, ?_⟩
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨ble_iff.1 h1, ble_iff.1 h2⟩
    · refine Or.inr ⟨ble_iff.1 h1, ?_⟩
      have h3 : 3145728 ≤ 3 * a₀ + u₀ + 2 * v₀ := ble_iff.1 h2
      norm_num
      exact h3
  | .t, a₀, _, _, _, _, _, h => ⟨.tip, by
      have h1 : 1048576 ≤ a₀ + w := ble_iff.1 h
      change 2 ^ 20 ≤ a₀ + w
      norm_num
      exact h1⟩
  | .l, _, _, _, _, _, _, h => ⟨.leaf, leafB_ok hK hcl hS h⟩
  | .z, _, _, _, _, _, _, h => ⟨.zero, zeroB_ok hK hcl hS h⟩
  | .a l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add a₀ a₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ x u₀ u₁ v₀ v₁) (treeB K w S r x a₁ u₀ u₁ v₀ v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutA _ L R, hL, hR⟩
  | .u l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add u₀ u₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ a₁ u₀ x v₀ v₁) (treeB K w S r a₀ a₁ x u₁ v₀ v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutU _ L R, hL, hR⟩
  | .v l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : letN (Nat.div (Nat.add v₀ v₁) 2) (fun x : ℕ => andB (treeB K w S l a₀ a₁ u₀ u₁ v₀ x) (treeB K w S r a₀ a₁ u₀ u₁ x v₁)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutV _ L R, hL, hR⟩
  | .xa x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutA x L R, hL, hR⟩
  | .xu x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutU x L R, hL, hR⟩
  | .xv x l r, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨L, hL⟩ := treeB_ok hK hcl hS l _ _ _ _ _ _ h1
    obtain ⟨R, hR⟩ := treeB_ok hK hcl hS r _ _ _ _ _ _ h2
    exact ⟨.cutV x L R, hL, hR⟩

end tree

/-- **One slab** (or any box): a tree in the sense of `Tree.OK`. -/
theorem slabOK_sound {cl : ℕ → ℕ → ℕ → ℝ → Prop} (hK : K.Is C) (hcl : Mono cl) {w : ℕ} {gl : List GM} {T : CT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (hg : Certified cl gl)
    (h : slabOK K w gl T a₀ a₁ u₀ u₁ v₀ v₁ = true) : ∃ T' : Tree, T'.OK cl C w ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ :=
  treeB_ok hK hcl (insGroups_all gl hg) T _ _ _ _ _ _ h

/- ### The unit triangle -/

theorem tipN_ok (hK : K.Is C) {w : ℕ} (hg : 1 ≤ cosq (RN (Nat.sub 1048576 w))) : tipNeed C w ≤ ((tipN K w : ℕ) : ℝ) / 2 ^ 60 := by
  have hB := bB_up hK (a := Nat.sub 1048576 w) (Nat.sub_le _ _) (Or.inr hg)
  have hT : Up (cmN K.tip 1000000 DD) (boundTip C) := by
    have := up_one.cm (c := K.tip) (d := 1000000) (q := boundTip C) (by norm_num) (by rw [hK.tip]; norm_num)
    rwa [mul_one] at this
  have hM := (hT.nat 18).add hB
  set M : ℕ := Nat.add (Nat.mul 18 (cmN K.tip 1000000 DD)) (bB K (Nat.sub 1048576 w))
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  have h1 := succ_div (Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M) (Nat.mul 144 (Nat.pow 2 180)) (by decide)
  have e1 : ((Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M : ℕ) : ℝ) = (w : ℝ) * w * 12511209943056100012309160619613 * M := by
    have : Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) M = w * w * 12511209943056100012309160619613 * M := rfl
    rw [this]; push_cast; rfl
  have e2 : ((Nat.mul 144 (Nat.pow 2 180) : ℕ) : ℝ) = 144 * 2 ^ 180 := by
    have : Nat.mul 144 (Nat.pow 2 180) = 144 * 2 ^ 180 := rfl
    rw [this]; norm_num
  rw [e1, e2] at h1
  unfold tipNeed
  rw [e0]
  set b : ℝ := boundB C (circR (π / 6 + ang (Nat.sub 1048576 w)))
  have h2 : (((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100 ≤ M := hM.2
  have hr : 0 ≤ ((18 : ℕ) : ℝ) * boundTip C + b := hM.1
  have h4 : π ^ 2 * 2 ^ 100 * ((((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100) ≤ 12511209943056100012309160619613 * M := mul_le_mul p2_ge h2 (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity)]
  calc (3 * ang w) ^ 2 * (boundTip C / 2 + b / 36) * 2 ^ 60 * (144 * 2 ^ 180) = (w : ℝ) * w * (π ^ 2 * 2 ^ 100 * ((((18 : ℕ) : ℝ) * boundTip C + b) * 2 ^ 100)) := by
        unfold ang; push_cast; ring
    _ ≤ (w : ℝ) * w * (12511209943056100012309160619613 * M) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem tipOK_sound {cl : ℕ → ℕ → ℕ → ℝ → Prop} (hK : K.Is C) (hcl : Mono cl) {w : ℕ} {gl : List GM} (hg : Certified cl gl) (h : tipOK K w gl = true) : TipOK cl C w := by
  unfold tipOK at h
  simp only [letN_eq] at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  have hS := insGroups_all gl hg
  have hn := tipN_ok (C := C) hK (ble_iff.1 h3)
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  unfold TipOK
  rw [e0]
  exact ⟨ble_iff.1 h1, (ble_iff.1 h2).trans (by norm_num), hasB_ok hcl hS h4 hn, hasB_ok hcl hS h5 hn, hasB_ok hcl hS h6 hn⟩

/- ### The whole domain -/

/-- Slab number `i`: `a` from `i·2^15` to `(i + 1)·2^15`, every `b₁`, `b₂ ≤ 45°`. -/
def slabBox (i : ℕ) : Box := ⟨i * 32768, (i + 1) * 32768, 0, 1572864, 0, 1572864⟩

theorem slabs_join {cl : ℕ → ℕ → ℕ → ℝ → Prop} {w : ℕ} (h : ∀ i < 32, ∃ T : Tree, T.OK cl C w (slabBox i)) : ∃ T : Tree, T.OK cl C w root := by
  have key : ∀ j < 32, ∃ T : Tree, T.OK cl C w ⟨(31 - j) * 32768, 1048576, 0, 1572864, 0, 1572864⟩ := by
    intro j
    induction j with
    | zero => intro _; exact h 31 (by norm_num)
    | succ j ih =>
      intro hj
      obtain ⟨T1, h1⟩ := ih (by omega)
      obtain ⟨T0, h0⟩ := h (31 - (j + 1)) (by omega)
      refine ⟨.cutA ((31 - j) * 32768) T0 T1, ?_, h1⟩
      have e : 31 - (j + 1) + 1 = 31 - j := by omega
      unfold slabBox at h0
      rw [e] at h0
      exact h0
  exact key 31 (by norm_num)

theorem gridMargin_mono (ws : List WaveCoef) (C : StepConst) : Mono (GridMargin ws C) := by
  rintro a u v m m' hm ⟨n, c, hn, hg, hc⟩
  exact ⟨n, c, hn, hg, hc.trans (neg_le_neg hm)⟩

/-- The groups of a list are certified for the table `ws`: `∀ s ∈ shs g ms, s.Holds ws C` for each of them. -/
def Held (ws : List WaveCoef) (C : StepConst) (gl : List GM) : Prop := ∀ p ∈ gl, ∀ s ∈ shs p.g p.ms, s.Holds ws C

theorem held_nil (ws : List WaveCoef) (C : StepConst) : Held ws C [] := fun p hp => absurd hp List.not_mem_nil
theorem held_cons {ws : List WaveCoef} {C : StepConst} {g : Group} {ms : List ℕ} {gl : List GM} (h : ∀ s ∈ shs g ms, s.Holds ws C) (hl : Held ws C gl) : Held ws C (⟨g, ms⟩ :: gl) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hl p hp
theorem held_app {ws : List WaveCoef} {C : StepConst} : ∀ {k l : List GM}, Held ws C k → Held ws C l → Held ws C (appL k l)
  | [], _, _, h => h
  | p :: _, _, h1, h2 => held_cons (h1 p List.mem_cons_self) (held_app (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) h2)

/-- **From the slabs to the certificate.** -/
theorem certificate_of_slabs {ws : List WaveCoef} {w : ℕ} (h : ∀ i < 32, ∃ T : Tree, T.OK (GridMargin ws C) C w (slabBox i)) (ht : TipOK (GridMargin ws C) C w) :
    Certificate ws C := by
  obtain ⟨T, hT⟩ := slabs_join h
  exact ⟨w, T, ht, hT⟩

/-- The two forms in which the slab files use the theorems. -/
theorem slab_ok {ws : List WaveCoef} (hK : K.Is C) {w i : ℕ} {gl : List GM} {T : CT} (hg : Held ws C gl) (h : slabOK K w gl T (i * 32768) ((i + 1) * 32768) 0 1572864 0 1572864 = true) :
    ∃ T' : Tree, T'.OK (GridMargin ws C) C w (slabBox i) := slabOK_sound hK (gridMargin_mono ws C) hg h

theorem tip_ok {ws : List WaveCoef} (hK : K.Is C) {w : ℕ} {gl : List GM} (hg : Held ws C gl) (h : tipOK K w gl = true) : TipOK (GridMargin ws C) C w :=
  tipOK_sound hK (gridMargin_mono ws C) hg h

end

end E99Hoop.PairCert
