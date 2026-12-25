module

public import E99Hoop.Slim.S02.LReal
public import E99Hoop.Slim.S02.LNum

@[expose] public section

/-!
# From the integers of a test to its real value (for S02's `RealStmt`)

* `VL`: the value at a position is linear in the digits; `VL_abs`: its size;
* `ct6_near`, `rec_one`: the control value in the turn and a recipe, integers against real functions, with the constant `kapR`;
* `fin`: the arithmetic of a test; `realStmt : RealStmt`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S18

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev

noncomputable section

namespace LRe

/- ### Linear in the digits -/

/-- The scalars of the two parts of a digit. -/
def ca (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y p i : ℕ) : ℤ :=
  ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) * ct (p * x) -
    ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y) * sn (p * x)
def cb (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y p i : ℕ) : ℤ :=
  -(ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) * sn (p * x)) -
    ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y) * ct (p * x)

/-- The value at a position from the digits `g`. -/
def VL (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y : ℕ) (g : Bool → ℕ → ℕ → ℤ) : ℤ :=
  ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (ca groups ct sn x y p i * g false p i + cb groups ct sn x y p i * g true p i)

variable (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y : ℕ)

theorem vint_VL (z : ℕ → ℕ → ℕ → ℤ × ℤ) (j : ℕ) : Vint groups ct sn z 1 x y j = VL groups ct sn x y fun im p i => part im (z p i j) := by
  unfold Vint Yint VL
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [one_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show part false (z p i j) = (z p i j).1 from rfl, show part true (z p i j) = (z p i j).2 from rfl]
  unfold ca cb
  ring

theorem VL_sub (g h : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => g im p i - h im p i) = VL groups ct sn x y g - VL groups ct sn x y h := by
  unfold VL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem VL_add (g h : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => g im p i + h im p i) = VL groups ct sn x y g + VL groups ct sn x y h := by
  unfold VL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem VL_mul (c : ℤ) (g : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => c * g im p i) = c * VL groups ct sn x y g := by
  unfold VL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem VL_zero : VL groups ct sn x y (fun _ _ _ => 0) = 0 := by
  unfold VL
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => by ring

theorem VL_ct6 (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℤ) (j : ℕ) :
    VL groups ct sn x y (fun im p i => ct6 n (G im p i) j) = ct6 n (fun j => VL groups ct sn x y fun im p i => G im p i j) j := by
  unfold ct6
  rw [VL_sub groups ct sn x y (fun im p i => 8 * G im p i j - G im p i ((j + 1) % n)) (fun im p i => G im p i ((j + (n - 1)) % n)),
    VL_sub groups ct sn x y (fun im p i => 8 * G im p i j) (fun im p i => G im p i ((j + 1) % n)), VL_mul groups ct sn x y 8 (fun im p i => G im p i j)]

theorem rcV_cons (n : ℕ) (v : ℕ → ℕ → ℤ) (t : Tm) (r : List Tm) (j : ℕ) : rcV n v (t :: r) j = t.z * ct6 n (v t.i) ((j + t.r) % n) + rcV n v r j := by
  unfold rcV
  rw [List.map_cons, List.sum_cons]

theorem VL_rcV (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) :
    VL groups ct sn x y (fun im p i => rcV n (G im p i) r j) = rcV n (fun s j => VL groups ct sn x y fun im p i => G im p i s j) r j := by
  induction r with
  | nil => exact VL_zero groups ct sn x y
  | cons t r ih =>
    simp only [rcV_cons]
    rw [VL_add groups ct sn x y (fun im p i => t.z * ct6 n (G im p i t.i) ((j + t.r) % n)) (fun im p i => rcV n (G im p i) r j), ih,
      VL_mul groups ct sn x y t.z (fun im p i => ct6 n (G im p i t.i) ((j + t.r) % n)), VL_ct6 groups ct sn x y n (fun im p i => G im p i t.i)]

theorem VL_tsV (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (L : Lvl) (d : Nd) (j : ℕ) :
    VL groups ct sn x y (fun im p i => tsV n (G im p i) L d j) = tsV n (fun s j => VL groups ct sn x y fun im p i => G im p i s j) L d j := by
  unfold tsV
  rw [VL_add groups ct sn x y (fun im p i => rcV n (G im p i) (L.rP.getD d.x []) j + rcV n (G im p i) (L.rM.getD d.y []) j)
      (fun im p i => rcV n (G im p i) (L.rV.getD d.v []) ((j + d.s) % n)),
    VL_add groups ct sn x y (fun im p i => rcV n (G im p i) (L.rP.getD d.x []) j) (fun im p i => rcV n (G im p i) (L.rM.getD d.y []) j), VL_rcV, VL_rcV, VL_rcV]

theorem sg_abs (w : PairCert.Wave) : |w.sg| ≤ 1 := by
  unfold PairCert.Wave.sg
  split_ifs <;> simp

theorem c_le {a b c d g T : ℤ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) (hg : |g| ≤ 1) :
    |a * b - g * c * d| ≤ 2 * T ^ 2 ∧ |-(a * b) - g * c * d| ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg _).trans ha
  have h1 : |a * b| ≤ T * T := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hT
  have h2 : |g * c * d| ≤ 1 * T * T := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hg hc (abs_nonneg _) zero_le_one) hd (abs_nonneg _) (by linarith)
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨q1, q2⟩ := abs_le.1 h2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The size of `VL`. -/
theorem VL_abs {T B : ℤ} (hc : ∀ k : ℕ, |ct k| ≤ T ∧ |sn k| ≤ T) (g : Bool → ℕ → ℕ → ℤ)
    (hg : ∀ p < 5, ∀ i < waveNum groups p, ∀ im : Bool, 2 * |g im p i| ≤ B) :
    |VL groups ct sn x y g| ≤ 2 * T ^ 2 * B * ((∑ p ∈ Finset.range 5, waveNum groups p : ℕ) : ℤ) := by
  have h : ∀ p ∈ Finset.range 5, |∑ i ∈ Finset.range (waveNum groups p), (ca groups ct sn x y p i * g false p i + cb groups ct sn x y p i * g true p i)| ≤
      2 * T ^ 2 * B * (waveNum groups p : ℤ) := by
    intro p hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * T ^ 2 * B) fun i hi => ?_).trans (le_of_eq ?_))
    · have g1 := hg p (Finset.mem_range.1 hp) i (Finset.mem_range.1 hi) false
      have g2 := hg p (Finset.mem_range.1 hp) i (Finset.mem_range.1 hi) true
      have sg := sg_abs ((groups.getD p []).getD i ⟨0, true⟩)
      have k1 : |ca groups ct sn x y p i| ≤ 2 * T ^ 2 := (c_le (hc _).1 (hc _).1 (hc _).2 (hc _).2 sg).1
      have k2 : |cb groups ct sn x y p i| ≤ 2 * T ^ 2 := (c_le (hc _).1 (hc _).2 (hc _).2 (hc _).1 sg).2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m1 := mul_le_mul_of_nonneg_right k1 (abs_nonneg (g false p i))
      have m2 := mul_le_mul_of_nonneg_right k2 (abs_nonneg (g true p i))
      have m3 := mul_le_mul_of_nonneg_left (show |g false p i| + |g true p i| ≤ B by linarith) (show 0 ≤ 2 * T ^ 2 by positivity)
      linarith
    · rw [Finset.card_range, nsmul_eq_mul]
      ring
  unfold VL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Nat.cast_sum, Finset.mul_sum]

/-- The number of waves. -/
theorem card_waves {Ws : List (List WaveCoef)} (h : Ws.length = 5) : ∑ p ∈ Finset.range 5, waveNum (wavesOf Ws) p = Ws.flatten.length := by
  have h1 := Round.flat_sum h (fun _ : WaveCoef => (1 : ℝ))
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, Round.pairs, Finset.sum_sigma] at h1
  have h2 : ((∑ p ∈ Finset.range 5, waveNum (wavesOf Ws) p : ℕ) : ℝ) = (Ws.flatten.length : ℝ) := by
    rw [h1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Round.wavesOf_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast h2

/- ### The turns -/

theorem per_mod {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) (m : ℕ) : f ((m % n : ℕ) : ℤ) = f (m : ℤ) := by
  rw [← h.nat_mul (m / n) ((m % n : ℕ) : ℤ)]
  congr 1
  exact_mod_cast Nat.mod_add_div' m n

theorem per_int {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) (x k : ℤ) : f (x + k * (n : ℤ)) = f x := by
  have h1 := h.int_mul k x
  rwa [Int.cast_id] at h1

theorem stepU_turn(ws : List WaveCoef) (θ : ℝ) (z : ℝ²) : stepU ws (θ + 2 * π) z = stepU ws θ z := by
  unfold stepU
  simp only [e_add_two_pi]

theorem sideVal_turn (ws : List WaveCoef) (m : ℝ²) (t B : ℝ) : Sound.sideVal ws m (t + 2 * π + π / 2) B = Sound.sideVal ws m (t + π / 2) B := by
  have a1 : t + 2 * π + π / 2 + B = t + π / 2 + B + 2 * π := by ring
  have a2 : t + 2 * π + π / 2 - B = t + π / 2 - B + 2 * π := by ring
  unfold Sound.sideVal
  rw [a1, a2]
  simp only [stepU_turn, e_add_two_pi]

theorem gs_turn (ws : List WaveCoef) (O : ℝ²) (R u v : ℝ) : S04.Gs ws O R (u + 2 * π) (v + 2 * π) = S04.Gs ws O R u v := by
  have h1 : (v + 2 * π - (u + 2 * π)) / 2 = (v - u) / 2 := by ring
  have h2 : (u + 2 * π + (v + 2 * π)) / 2 = (u + v) / 2 + 2 * π := by ring
  have h3 : v + 2 * π - (u + 2 * π) = v - u := by ring
  unfold S04.Gs
  rw [h1, h2, h3, e_add_two_pi, sideVal_turn]

theorem sdG_per (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n : ℕ} (hn : 0 < n) (s : Sd) : Function.Periodic (sdG ws O R n s) (n : ℤ) := by
  intro t
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : 2 * π / (n : ℝ) * n = 2 * π := div_mul_cancel₀ _ hn'
  have e1 : 2 * π / (n : ℝ) * ((t + (n : ℤ) : ℤ) : ℝ) + ang s.p1 = 2 * π / n * t + ang s.p1 + 2 * π := by
    push_cast
    linear_combination h
  have e2 : 2 * π / (n : ℝ) * (t : ℝ) + ang s.p1 + 2 * π + 2 * ang s.A = 2 * π / n * t + ang s.p1 + 2 * ang s.A + 2 * π := by ring
  unfold sdG
  rw [e1, e2, gs_turn]

theorem ctR_per {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) : Function.Periodic (ctR f) (n : ℤ) := by
  intro t
  unfold ctR
  rw [show t + (n : ℤ) - 1 = t - 1 + n by ring, show t + (n : ℤ) + 1 = t + 1 + n by ring, h t, h (t - 1), h (t + 1)]

theorem recR_per {n : ℕ} {f : ℕ → ℤ → ℝ} (h : ∀ i : ℕ, Function.Periodic (f i) (n : ℤ)) (r : List Tm) : Function.Periodic (recR f r) (n : ℤ) := by
  intro t
  unfold recR
  refine congrArg List.sum (List.map_congr_left fun τ _ => ?_)
  rw [show t + (n : ℤ) + (τ.r : ℤ) = t + τ.r + n by ring, h τ.i]

/-- The control value in the turn. -/
theorem ct6_near {n : ℕ} (hn : 0 < n) {S E : ℝ} (v : ℕ → ℤ) {f : ℤ → ℝ} (sh : ℝ) (hf : Function.Periodic f (n : ℤ))
    (h : ∀ j < n, |(v j : ℝ) / S - (f j + sh)| ≤ E) {j : ℕ} (hj : j < n) : |((ct6 n v j : ℤ) : ℝ) / (6 * S) - (ctR f j + sh)| ≤ 5 / 3 * E := by
  have h1 := h j hj
  have h2 := h ((j + 1) % n) (Nat.mod_lt _ hn)
  have h3 := h ((j + (n - 1)) % n) (Nat.mod_lt _ hn)
  rw [per_mod hf, show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; rfl] at h2
  rw [per_mod hf, show ((j + (n - 1) : ℕ) : ℤ) = (j : ℤ) - 1 + n by omega, hf] at h3
  have e1 : ((ct6 n v j : ℤ) : ℝ) / (6 * S) = (8 * ((v j : ℝ) / S) - (v ((j + 1) % n) : ℝ) / S - (v ((j + (n - 1)) % n) : ℝ) / S) / 6 := by
    unfold ct6
    push_cast
    ring
  rw [e1, ctR]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

/- ### A recipe -/

theorem comb (r : List Tm) (g X sh κ : Tm → ℝ) (D : ℝ) (h : ∀ t ∈ r, |X t - (g t + sh t)| ≤ D ∧ |κ t - 2 ^ 60 * (1 - sh t)| ≤ 3) :
    2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ) * g t).sum ≤ 2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ) * X t).sum + (r.map fun t : Tm => (t.z : ℝ) * κ t).sum -
      2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ)).sum + (2 ^ 60 * D + 3) * (r.map fun t : Tm => (t.w : ℝ)).sum := by
  induction r with
  | nil => simp
  | cons t r ih =>
    have ih' := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    have hw : (0 : ℝ) ≤ t.w := Nat.cast_nonneg _
    have hz : (t.z : ℝ) = t.w ∨ (t.z : ℝ) = -t.w := by
      unfold Tm.z
      split_ifs <;> simp
    have key : 2 ^ 60 * ((t.z : ℝ) * g t) ≤ 2 ^ 60 * ((t.z : ℝ) * X t) + (t.z : ℝ) * κ t - 2 ^ 60 * (t.z : ℝ) + (2 ^ 60 * D + 3) * (t.w : ℝ) := by
      rcases hz with e | e <;> rw [e]
      · have k := mul_le_mul_of_nonneg_left (show 2 ^ 60 * (g t - X t + 1) - κ t ≤ 2 ^ 60 * D + 3 by linarith) hw
        linarith
      · have k := mul_le_mul_of_nonneg_left (show 2 ^ 60 * (X t - g t - 1) + κ t ≤ 2 ^ 60 * D + 3 by linarith) hw
        linarith
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem sumS_real (f : Tm → ℕ) (r : List Tm) :
    ((sumS false f r : ℕ) : ℝ) - ((sumS true f r : ℕ) : ℝ) = (r.map fun t : Tm => if t.ng = true then -((f t : ℕ) : ℝ) else ((f t : ℕ) : ℝ)).sum ∧
      ((sumS false f r : ℕ) : ℝ) + ((sumS true f r : ℕ) : ℝ) = (r.map fun t : Tm => ((f t : ℕ) : ℝ)).sum := by
  induction r with
  | nil => simp [sumS]
  | cons t r ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← i1, ← i2]
    obtain ⟨i, k, ng, w⟩ := t
    cases ng with
    | false =>
      have a : sumS false f (⟨i, k, false, w⟩ :: r) = f ⟨i, k, false, w⟩ + sumS false f r := rfl
      have b : sumS true f (⟨i, k, false, w⟩ :: r) = sumS true f r := rfl
      rw [a, b, Nat.cast_add, if_neg Bool.false_ne_true]
      constructor <;> ring
    | true =>
      have a : sumS false f (⟨i, k, true, w⟩ :: r) = sumS false f r := rfl
      have b : sumS true f (⟨i, k, true, w⟩ :: r) = f ⟨i, k, true, w⟩ + sumS true f r := rfl
      rw [a, b, Nat.cast_add, if_pos rfl]
      constructor <;> ring

/-- The constant of a recipe as a real number, and the sum of its weights. -/
theorem kap_real {e1 Dc : ℕ} {ks : List ℕ} {r : List Tm} (hk : 1 ≤ kapR e1 ks r) (hw : sumS false Tm.w r = Dc + sumS true Tm.w r) :
    ((kapR e1 ks r : ℕ) : ℝ) = 1 + (r.map fun t : Tm => (t.z : ℝ) * ((ks.getD t.i 0 : ℕ) : ℝ)).sum + e1 * (r.map fun t : Tm => (t.w : ℝ)).sum ∧
      (r.map fun t : Tm => (t.z : ℝ)).sum = Dc := by
  obtain ⟨a1, -⟩ := sumS_real (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r
  obtain ⟨b1, b2⟩ := sumS_real Tm.w r
  have c1 : (r.map fun t : Tm => if t.ng = true then -((Nat.mul t.w (nthL 0 ks t.i) : ℕ) : ℝ) else ((Nat.mul t.w (nthL 0 ks t.i) : ℕ) : ℝ)).sum =
      (r.map fun t : Tm => (t.z : ℝ) * ((ks.getD t.i 0 : ℕ) : ℝ)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Nat.mul_eq, nthL_eq, Nat.cast_mul]
    unfold Tm.z
    split_ifs
    · rw [Int.cast_neg, Int.cast_natCast]
      ring
    · rw [Int.cast_natCast]
  have c2 : (r.map fun t : Tm => if t.ng = true then -((t.w : ℕ) : ℝ) else ((t.w : ℕ) : ℝ)).sum = (r.map fun t : Tm => (t.z : ℝ)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    unfold Tm.z
    split_ifs
    · rw [Int.cast_neg, Int.cast_natCast]
    · rw [Int.cast_natCast]
  rw [c1] at a1
  rw [c2] at b1
  have ek : kapR e1 ks r = sumS false (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r + e1 * (sumS false Tm.w r + sumS true Tm.w r) + 1 -
      sumS true (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r := rfl
  rw [ek] at hk ⊢
  have hw' : ((sumS false Tm.w r : ℕ) : ℝ) = Dc + ((sumS true Tm.w r : ℕ) : ℝ) := by exact_mod_cast hw
  constructor
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, b2, Nat.cast_one, ← a1]
    ring
  · linarith

theorem rcV_div (n : ℕ) (V : ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) (S : ℝ) :
    (r.map fun t : Tm => (t.z : ℝ) * (((ct6 n (V t.i) ((j + t.r) % n) : ℤ) : ℝ) / (6 * S))).sum = ((rcV n V r j : ℤ) : ℝ) / (6 * S) := by
  induction r with
  | nil => simp [rcV]
  | cons t r ih =>
    rw [List.map_cons, List.sum_cons, ih, rcV_cons, Int.cast_add, Int.cast_mul]
    ring

/-- **A recipe**, integers against real functions. -/
theorem rec_one {n ns Dc e1 : ℕ} (hn : 0 < n) {S D : ℝ} {ks : List ℕ} (V : ℕ → ℕ → ℤ) {g : ℕ → ℤ → ℝ} {sh : ℕ → ℝ} (hg : ∀ i : ℕ, Function.Periodic (g i) (n : ℤ))
    {r : List Tm} (hr : ∀ t ∈ r, t.i < ns) (hw : sumS false Tm.w r = Dc + sumS true Tm.w r) (hk : 1 ≤ kapR e1 ks r)
    (hV : ∀ i < ns, ∀ j < n, |((ct6 n (V i) j : ℤ) : ℝ) / (6 * S) - (g i j + sh i)| ≤ D) (hκ : ∀ i < ns, |((ks.getD i 0 : ℕ) : ℝ) - 2 ^ 60 * (1 - sh i)| ≤ 3)
    (he : 2 ^ 60 * D + 3 ≤ e1) (j : ℕ) :
    2 ^ 60 * recR g r j ≤ 2 ^ 60 * (((rcV n V r j : ℤ) : ℝ) / (6 * S)) + ((kapR e1 ks r : ℕ) : ℝ) - 2 ^ 60 * Dc := by
  have c := comb r (fun t : Tm => g t.i ((j : ℤ) + (t.r : ℤ))) (fun t : Tm => ((ct6 n (V t.i) ((j + t.r) % n) : ℤ) : ℝ) / (6 * S)) (fun t : Tm => sh t.i)
    (fun t : Tm => ((ks.getD t.i 0 : ℕ) : ℝ)) D (fun t ht => by
      refine ⟨?_, hκ _ (hr t ht)⟩
      have h1 := hV t.i (hr t ht) ((j + t.r) % n) (Nat.mod_lt _ hn)
      rwa [per_mod (hg t.i), Nat.cast_add] at h1)
  obtain ⟨k1, k2⟩ := kap_real hk hw
  rw [rcV_div, k2] at c
  have c' : 2 ^ 60 * recR g r j ≤ _ := c
  have sw : 0 ≤ (r.map fun t : Tm => (t.w : ℝ)).sum := List.sum_nonneg fun z hz => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
    exact Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_right he sw
  linarith

theorem recOK_ex {l : LP} {n ns Dc : ℕ} {r : List Tm} (h : recOK l n ns Dc r = true) : (∀ t ∈ r, t.i < ns) ∧ sumS false Tm.w r = Dc + sumS true Tm.w r := by
  unfold recOK at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  exact ⟨fun t ht => ble_iff.1 (andB_iff.1 (allL_mem _ _ h1 t ht)).1, Nat.eq_of_beq_eq_true (andB_iff.1 h2).1⟩

theorem getD_mem {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem getD_mapL {α β : Type} (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) (d : α) (d' : β) : (mapL f l).getD i d' = f (l.getD i d) := by
  rw [mapL_eq, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getD_eq_getElem _ _ h]

/-- **The arithmetic of a test.** -/
theorem fin {q a t K A Z T Dc V er : ℝ} (hq : 0 < q) (ha : 0 < a) (ht : 0 < t) (h1 : T ≤ a * V + 2 * t ^ 2 * (3 * a) * K) (h2 : V + t * A ≤ 18 * Dc * q * (t * t))
    (h3 : 6 * q * t * Z ≤ 2 ^ 60 * A) (h4 : 2 ^ 60 * (K / q) ≤ er) : 2 ^ 60 * (T / (6 * (q * a * t ^ 2))) ≤ 3 * 2 ^ 60 * Dc - Z + er := by
  have k : T / (6 * (q * a * t ^ 2)) ≤ 3 * Dc - Z / 2 ^ 60 + K / q := by
    rw [div_le_iff₀ (by positivity)]
    have e0 : K / q * q = K := div_mul_cancel₀ _ hq.ne'
    have e1 : (3 * Dc - Z / 2 ^ 60 + K / q) * (6 * (q * a * t ^ 2)) = 18 * Dc * q * a * t ^ 2 - Z / 2 ^ 60 * (6 * q * a * t ^ 2) + 6 * K * a * t ^ 2 := by
      linear_combination (6 * a * t ^ 2) * e0
    have g1 := mul_le_mul_of_nonneg_left h2 ha.le
    have g2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a * t / 2 ^ 60 by positivity)
    rw [e1]
    linarith
  linarith

end LRe

open LRe

/-- **From the integers of a test to its real value.** -/
theorem realStmt : RealStmt := by
  intro Ws P C D1 gs l L td ed hP hW hO hBd hnode hgs0 hgs1 hsu hL hlev hEd d hT x y hx hy t
  obtain ⟨eT, heT0, heT1, hTr, herr⟩ := hL.err
  have htt := hL.tt_lo
  have hn : 0 < P.n := Nat.mul_pos (by have := hP.c_lo; omega) hP.nc_pos
  have hN : 0 < 2 * l.H := by have := hL.trans.H_pos; omega
  -- the small numbers
  unfold levS levC at hlev
  obtain ⟨h1, h2⟩ := andB_iff.1 hlev
  obtain ⟨hsd, h3⟩ := andB_iff.1 h2
  obtain ⟨hrP, h4⟩ := andB_iff.1 h3
  obtain ⟨hrM, hrV⟩ := andB_iff.1 h4
  have ha : L.a ≤ 1048576 := ble_iff.1 (andB_iff.1 h1).1
  rw [S03.PackW.lenL_eq] at hrP hrM hrV
  clear hlev h1 h2 h3 h4
  have hlen : (sdsOf P L).length = L.sd.length := by
    unfold sdsOf
    rw [mapL_eq, List.length_map]
  -- a turn
  obtain ⟨j, k, hj, rfl⟩ : ∃ (j : ℕ) (k : ℤ), j < P.n ∧ t = (j : ℤ) + k * (P.n : ℤ) := by
    have hn' : (0 : ℤ) < (P.n : ℤ) := by exact_mod_cast hn
    have e1 := Int.toNat_of_nonneg (Int.emod_nonneg t hn'.ne')
    refine ⟨(t % (P.n : ℤ)).toNat, t / (P.n : ℤ), ?_, ?_⟩
    · have e2 := Int.emod_lt_of_pos t hn'
      omega
    · rw [e1]
      linarith [Int.mul_ediv_add_emod t (P.n : ℤ), mul_comm (P.n : ℤ) (t / (P.n : ℤ))]
  -- the sides
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = circR (π / 6 + ang L.a) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ P.sx * (l.tt : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → ℕ → ℤ, V = fun s j => Vint (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H))
      (Xint P td ed [cP P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩), cM P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩)]) 1 x y j := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℤ → ℝ, g = fun i => ctR (sdG Ws.flatten (S04.gridN (2 * l.H) x y) R P.n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩)) := ⟨_, rfl⟩
  have hg : ∀ i : ℕ, Function.Periodic (g i) (P.n : ℤ) := fun i => by
    rw [hgd]
    exact ctR_per (sdG_per _ _ _ hn _)
  have hside : ∀ i < L.sd.length,
      (∀ j < P.n, |((V i j : ℤ) : ℝ) / S - (sdG Ws.flatten (S04.gridN (2 * l.H) x y) R P.n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩) j + shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤
        ESide P C D1 eT gs l.tt Ws.flatten.length) ∧
      |(((kapsOf P L).getD i 0 : ℕ) : ℝ) - 2 ^ 60 * (1 - shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤ 3 := by
    intro i hi
    have hi' : i < (sdsOf P L).length := by rwa [hlen]
    have hs1 := allL_mem _ _ hsd _ (getD_mem hi' ⟨0, 0, 0, 0, 0, 0⟩)
    obtain ⟨f1, f2, f3, f4, f5⟩ := sd_of (P := P) ha (by have := hL.ff_hi; omega) hs1
    have hget : (sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩ = fillB (tabAt (Nat.add 21 P.ff)) (saOf L) (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩) := by
      unfold sdsOf
      exact getD_mapL _ _ hi _ _
    have eA : ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).A = (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A := by rw [hget, fillB]
    have ep : ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 = (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 := by rw [hget, fillB]
    constructor
    · intro j hj
      have h := realSideStmt P Ws C D1 td ed (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) l.tt (2 * l.H) eT gs L.a (offsOf P L) _ hP hW hL.ch hO hBd hTr hN heT0 heT1.le htt hgs0 hgs1
        hnode hsu f1 f2 f3 f4 ha f5 hEd x y j hj
      rw [← hR, ← hS] at h
      unfold sdG at h ⊢
      rw [eA, ep] at h
      rw [hVd]
      exact h
    · have h := kapStmt L.a _ ha f1.A
      rw [← hR] at h
      have ek : (kapsOf P L).getD i 0 = kapU (saOf L) ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).A := by
        unfold kapsOf
        exact getD_mapL (fun d : Sd => kapU (saOf L) d.A) _ hi' _ _
      rw [ek, ← eA]
      exact h
  have hV6 : ∀ i < L.sd.length, ∀ j < P.n, |((ct6 P.n (V i) j : ℤ) : ℝ) / (6 * S) - (g i j + shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤
      5 / 3 * ESide P C D1 eT gs l.tt Ws.flatten.length := fun i hi j hj => by
    rw [hgd]
    exact ct6_near hn (V i) _ (sdG_per _ _ _ hn _) (hside i hi).1 hj
  -- the three recipes
  obtain ⟨i1, i2, i3, -, k1, k2, k3, A, z, hA, hz, hθ⟩ := hT
  obtain ⟨a1, a2⟩ := recOK_ex (allL_mem _ _ hrP _ (getD_mem i1 []))
  obtain ⟨b1, b2⟩ := recOK_ex (allL_mem _ _ hrM _ (getD_mem i2 []))
  obtain ⟨c1, c2⟩ := recOK_ex (allL_mem _ _ hrV _ (getD_mem i3 []))
  have r1 := rec_one hn V hg a1 a2 k1 hV6 (fun i hi => (hside i hi).2) herr j
  have r2 := rec_one hn V hg b1 b2 k2 hV6 (fun i hi => (hside i hi).2) herr j
  have r3 := rec_one hn V hg c1 c2 k3 hV6 (fun i hi => (hside i hi).2) herr ((j + d.s) % P.n)
  -- the cut
  have hc : ∀ i : ℕ, |ctN l.tt (2 * l.H) i| ≤ (l.tt : ℤ) ∧ |snN l.tt (2 * l.H) i| ≤ (l.tt : ℤ) := fun i => trigN_le hTr heT1 i
  have q1 := VL_abs (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) x y (B := 3 * 2 ^ l.m1) hc
    (fun im p i => 2 ^ l.m1 * part im (z p i j) - tsV P.n (sdV P td ed L im p i) L d j) (fun p hp i hi im => hz p hp i hi j hj im)
  have q2 : (fun s j => VL (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) x y fun im p i => sdV P td ed L im p i s j) = V := by
    rw [hVd]
    funext s j
    exact (vint_VL _ _ _ _ _ _ _).symm
  rw [VL_sub _ _ _ _ _ (fun im p i => 2 ^ l.m1 * part im (z p i j)) (fun im p i => tsV P.n (sdV P td ed L im p i) L d j),
    VL_mul _ _ _ _ _ (2 ^ l.m1) (fun im p i => part im (z p i j)), VL_tsV, q2, ← vint_VL, card_waves hW.1] at q1
  have q3 : tsV P.n V L d j ≤ 2 ^ l.m1 * Vz l (wavesOf Ws) z x y j + 2 * (l.tt : ℤ) ^ 2 * (3 * 2 ^ l.m1) * (Ws.flatten.length : ℤ) := by
    have q4 := (abs_le.1 q1).1
    unfold Vz
    linarith
  have t1 : ((tsV P.n V L d j : ℤ) : ℝ) ≤ 2 ^ l.m1 * ((Vz l (wavesOf Ws) z x y j : ℤ) : ℝ) + 2 * (l.tt : ℝ) ^ 2 * (3 * 2 ^ l.m1) * (Ws.flatten.length : ℝ) := by
    exact_mod_cast q3
  have t2 : ((Vz l (wavesOf Ws) z x y j : ℤ) : ℝ) + (l.tt : ℝ) * (A : ℝ) ≤ 18 * (L.Dc : ℝ) * 2 ^ (P.sx - l.m1) * ((l.tt : ℝ) * (l.tt : ℝ)) := by
    have h := hθ x y j hx hy hj
    have e1 : thMax P l L.Dc = 18 * L.Dc * 2 ^ (P.sx - l.m1) * (l.tt * l.tt) := rfl
    rw [e1] at h
    exact_mod_cast h
  have t3 : 6 * (2 : ℝ) ^ (P.sx - l.m1) * (l.tt : ℝ) * (((kapR l.e1 (kapsOf P L) (L.rP.getD d.x []) : ℕ) : ℝ) + ((kapR l.e1 (kapsOf P L) (L.rM.getD d.y []) : ℕ) : ℝ) +
      ((kapR l.e1 (kapsOf P L) (L.rV.getD d.v []) : ℕ) : ℝ) + ((L.Dc : ℝ) * (L.m : ℝ) + (l.er : ℝ))) ≤ 2 ^ 60 * (A : ℝ) := by
    unfold S02.Lev.kR at hA
    exact_mod_cast hA
  have tt0 : (0 : ℝ) < l.tt := by
    have : 0 < l.tt := by omega
    exact_mod_cast this
  have t4 := fin (by positivity) (by positivity) tt0 t1 t2 t3 hL.cut
  have e1 : (2 : ℝ) ^ P.sx = 2 ^ (P.sx - l.m1) * 2 ^ l.m1 := by rw [← pow_add, Nat.sub_add_cancel hL.pack.m1_hi]
  rw [← e1, ← hS] at t4
  have e2 : ((tsV P.n V L d j : ℤ) : ℝ) / (6 * S) = ((rcV P.n V (L.rP.getD d.x []) j : ℤ) : ℝ) / (6 * S) + ((rcV P.n V (L.rM.getD d.y []) j : ℤ) : ℝ) / (6 * S) +
      ((rcV P.n V (L.rV.getD d.v []) ((j + d.s) % P.n) : ℤ) : ℝ) / (6 * S) := by
    unfold tsV
    rw [Int.cast_add, Int.cast_add]
    ring
  rw [e2] at t4
  -- the value of the test
  have e3 : nodeR Ws.flatten (S04.gridN (2 * l.H) x y) R P.n L d ((j : ℤ) + k * (P.n : ℤ)) =
      recR g (L.rP.getD d.x []) (j : ℤ) + recR g (L.rM.getD d.y []) (j : ℤ) + recR g (L.rV.getD d.v []) (((j + d.s) % P.n : ℕ) : ℤ) := by
    have e4 : nodeR Ws.flatten (S04.gridN (2 * l.H) x y) R P.n L d ((j : ℤ) + k * (P.n : ℤ)) =
        recR g (L.rP.getD d.x []) ((j : ℤ) + k * (P.n : ℤ)) + recR g (L.rM.getD d.y []) ((j : ℤ) + k * (P.n : ℤ)) +
          recR g (L.rV.getD d.v []) ((j : ℤ) + k * (P.n : ℤ) + (d.s : ℤ)) := by
      rw [hgd]
      rfl
    rw [e4, per_mod (recR_per hg _), Nat.cast_add, show (j : ℤ) + k * (P.n : ℤ) + (d.s : ℤ) = (j : ℤ) + (d.s : ℤ) + k * (P.n : ℤ) by ring, per_int (recR_per hg _),
      per_int (recR_per hg _), per_int (recR_per hg _)]
  rw [← hR, e3]
  have e5 : (L.Dc : ℝ) * L.m / 2 ^ 60 * 2 ^ 60 = L.Dc * L.m := div_mul_cancel₀ _ (by positivity)
  linarith

end

end E99Hoop.Slim.S18
