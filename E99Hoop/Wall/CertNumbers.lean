module

public import E99Hoop.Wall.CertForms

@[expose] public section

/-!
# The numbers of `WallCert`: a step function from integer data (Lemma 4.8 (c), A.4.3; Lean push HWALL, helper G)

The tilts in `(0, 30°]` are cut at `ang r = arctan (√3 · r / 49152)`, `r` natural. A *piece* ends at `ang p.r`, carries the value `p.v / 10⁷`, and has one source: a list
cell (`src = 0`, value `val / 16384`) or the family number `src - 1`. Here are the tests on natural numbers and what they prove:

* `certGood_sound`: at a good tilt some wall costs at most the step function `stepA`;
* `int_step`: the integral of `(stepA - c)⁺` is at most a natural number `tot` over `10¹⁹`.
-/

open Real MeasureTheory

namespace E99Hoop.Cert

noncomputable section

/- ### The angles -/

/-- The angle of slope `r / 49152`. -/
def ang (r : ℕ) : ℝ := Real.arctan (√3 * ((r : ℝ) / 49152))

theorem ang_strictMono : StrictMono ang := by
  intro a b h
  apply Real.arctan_strictMono
  have h1 : (a : ℝ) < b := by exact_mod_cast h
  have h3 : 0 < √3 := by positivity
  gcongr

theorem ang_zero : ang 0 = 0 := by simp [ang]

theorem ang_end : ang 16384 = π / 6 := by
  rw [ang, ← Real.arctan_inv_sqrt_three]
  congr 1
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  field_simp
  push_cast
  linarith

/-- `arctan` between two points, by the slope at the smaller one. -/
theorem arctan_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Real.arctan b - Real.arctan a ≤ (b - a) / (1 + a ^ 2) := by
  have h := (convex_Ici a).image_sub_le_mul_sub_of_deriv_le (f := Real.arctan) (C := 1 / (1 + a ^ 2)) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn (by
      intro x hx
      rw [interior_Ici] at hx
      have hx' : a < x := hx
      rw [Real.deriv_arctan]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith) a (Set.self_mem_Ici) b hab hab
  calc _ ≤ 1 / (1 + a ^ 2) * (b - a) := h
    _ = _ := by ring

/-- A bound for `|arctan (√3 p / m) - arctan (√3 q / m)|` in units `1 / (10⁷ S)`. -/
def gap (S p q m : ℕ) : ℕ := (max p q - min p q) * m * (17320509 * S) / (m ^ 2 + 3 * (min p q) ^ 2) + 1

theorem sqrt3_lt : √3 < 1.7320509 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem lt_sqrt3 : 1.7320508 < √3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem div_le_cast (A : ℕ) {B : ℕ} (hB : 0 < B) : (A : ℝ) / B ≤ ((A / B + 1 : ℕ) : ℝ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ hB']
  have h := Nat.lt_div_mul_add (a := A) hB
  have h1 : (A : ℝ) < ((A / B * B + B : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  linarith

theorem gap_comm (S p q m : ℕ) : gap S p q m = gap S q p m := by simp only [gap, max_comm, min_comm]

theorem gap_le {S p q m : ℕ} (hS : 0 < S) (hm : 0 < m) (h : p ≤ q) :
    Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m)) ≤ (gap S p q m : ℝ) / (10 ^ 7 * S) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast h
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := arctan_sub_le (a := √3 * ((p : ℝ) / m)) (b := √3 * ((q : ℝ) / m)) (by positivity) (by gcongr)
  refine h1.trans ?_
  have h2 := div_le_cast ((q - p) * m * (17320509 * S)) (B := m ^ 2 + 3 * p ^ 2) (by positivity)
  have e1 : gap S p q m = (q - p) * m * (17320509 * S) / (m ^ 2 + 3 * p ^ 2) + 1 := by rw [gap, max_eq_right h, min_eq_left h]
  rw [← e1] at h2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  have e2 : (√3 * ((q : ℝ) / m) - √3 * ((p : ℝ) / m)) / (1 + (√3 * ((p : ℝ) / m)) ^ 2) * (10 ^ 7 * S) =
      ((q : ℝ) - p) * m * (√3 * 10 ^ 7 * S) / ((m : ℝ) ^ 2 + 3 * (p : ℝ) ^ 2) := by
    rw [mul_pow, h3]
    field_simp
  rw [e2]
  have h4 : √3 * 10 ^ 7 ≤ 17320509 := by linarith [sqrt3_lt]
  have h5 : (0 : ℝ) ≤ (q : ℝ) - p := by linarith
  gcongr

theorem abs_gap_le {S p q m : ℕ} (hS : 0 < S) (hm : 0 < m) :
    |Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m))| ≤ (gap S p q m : ℝ) / (10 ^ 7 * S) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ {p q : ℕ}, p ≤ q → 0 ≤ Real.arctan (√3 * ((q : ℝ) / m)) - Real.arctan (√3 * ((p : ℝ) / m)) := by
    intro p q h
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast h
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone (by gcongr))
  rcases le_total p q with h | h
  · rw [abs_of_nonneg (key h)]
    exact gap_le hS hm h
  · rw [abs_sub_comm, abs_of_nonneg (key h), gap_comm]
    exact gap_le hS hm h

/- ### Pieces, their tests -/

/-- A piece: it ends at `ang r`, has the value `v / 10⁷`; `src = 0`: a list cell of value `val / 16384`; `src = i + 1`: the family `i`. -/
structure Pc where
  r : ℕ
  v : ℕ
  src : ℕ
  val : ℕ

/-- The eight families: the vector `(a, b)`, then `F · 10⁷`, `C · 100`, `X · 10⁵`. -/
def fam : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 3597800, 879, 262)
  | 1 => (4, 1, 3590400, 2898, 99)
  | 2 => (3, 1, 3671800, 2598, 92)
  | 3 => (5, 2, 3629100, 2486, 93)
  | 4 => (2, 1, 3704500, 1470, 154)
  | 5 => (3, 2, 3683300, 3577, 67)
  | 6 => (4, 3, 3783300, 2670, 51)
  | _ => (1, 1, 3744000, 616, 264)

/-- What helper F proves of the family `i`. -/
def FamOK (i : ℕ) : Prop :=
  FamCost (fam i).1 (fam i).2.1 (((fam i).2.2.1 : ℝ) / 10 ^ 7) (((fam i).2.2.2.1 : ℝ) / 100) (((fam i).2.2.2.2 : ℝ) / 10 ^ 5)

/-- The distance of `ang r` from the angle of `(a, b)`, in units `10⁻⁹`, rounded up. -/
def dst (a b r : ℕ) : ℕ := gap 100 (b * 49152) (r * (2 * a + b)) (49152 * (2 * a + b))

/-- The test of a piece that begins at `ang r0`. -/
def chk (r0 : ℕ) (p : Pc) : Bool :=
  bif Nat.beq p.src 0 then
    Nat.ble p.v 4330128 && Nat.ble ((4330128 - p.v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * p.r ^ 2))) (3 * p.val ^ 2 * 49152 ^ 2 * 10 ^ 14)
  else
    (fun q : ℕ × ℕ × ℕ × ℕ × ℕ => (fun x : ℕ =>
        Nat.ble 1 (2 * q.1 + q.2.1) && (Nat.ble x (q.2.2.2.2 * 10 ^ 4) && Nat.ble (q.2.2.1 * 10 ^ 4 + q.2.2.2.1 * x) (p.v * 10 ^ 4)))
      (max (dst q.1 q.2.1 r0) (dst q.1 q.2.1 p.r))) (fam (p.src - 1))

/-- All tests: the pieces go up, and each passes. -/
def certGood : ℕ → List Pc → Bool
  | _, [] => true
  | r0, p :: t => Nat.blt r0 p.r && (chk r0 p && certGood p.r t)

/-- The list cells among the pieces: `(r0, r1, val)`. -/
def cellsOf : ℕ → List Pc → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | r0, p :: t => bif Nat.beq p.src 0 then (r0, p.r, p.val) :: cellsOf p.r t else cellsOf p.r t

/-- Where the pieces end. -/
def endR : ℕ → List Pc → ℕ
  | r0, [] => r0
  | _, p :: t => endR p.r t

/-- The step function. -/
def stepA : List Pc → ℝ → ℝ
  | [], _ => 0
  | p :: t, x => if x ≤ ang p.r then (p.v : ℝ) / 10 ^ 7 else stepA t x

theorem stepA_nonneg : ∀ (L : List Pc) (x : ℝ), 0 ≤ stepA L x
  | [], _ => le_rfl
  | p :: t, x => by
    rw [stepA]
    split_ifs
    · positivity
    · exact stepA_nonneg t x

theorem stepA_le {V : ℕ} : ∀ {L : List Pc}, (L.all fun p => Nat.ble p.v V) = true → ∀ x : ℝ, stepA L x ≤ (V : ℝ) / 10 ^ 7
  | [], _, x => by
    rw [stepA]
    positivity
  | p :: t, h, x => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [stepA]
    split_ifs
    · have h1 : (p.v : ℝ) ≤ V := by exact_mod_cast Nat.le_of_ble_eq_true h.1
      gcongr
    · exact stepA_le h.2 x

theorem measurable_stepA : ∀ L : List Pc, Measurable (stepA L)
  | [] => measurable_const
  | p :: t => by
    have h : stepA (p :: t) = fun x => if x ≤ ang p.r then (p.v : ℝ) / 10 ^ 7 else stepA t x := by
      funext x
      rw [stepA]
    rw [h]
    exact Measurable.ite measurableSet_Iic measurable_const (measurable_stepA t)

/- ### What the tests prove at a tilt -/

/-- A tilt in `(0, 30°)` below `ang r1` has slope at most `r1 / 49152`. -/
theorem tan_le_of_le_ang {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r : ℕ} (h : τ ≤ ang r) : Real.tan τ ≤ √3 * ((r : ℝ) / 49152) := by
  have h1 : Real.arctan (Real.tan τ) = τ := Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])
  rw [← Real.arctan_strictMono.le_iff_le, h1]
  exact h

theorem le_tan_of_ang_le {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r : ℕ} (h : ang r ≤ τ) : √3 * ((r : ℝ) / 49152) ≤ Real.tan τ := by
  have h1 : Real.arctan (Real.tan τ) = τ := Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])
  rw [← Real.arctan_strictMono.le_iff_le, h1]
  exact h

theorem sqrt3_div_four_le : √3 / 4 ≤ (4330128 : ℝ) / 10 ^ 7 := by linarith [sqrt3_lt]

/-- A list cell. -/
theorem list_value {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) {r v val : ℕ} (h : τ ≤ ang r) (hv : v ≤ 4330128)
    (hc : (4330128 - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * r ^ 2)) ≤ 3 * val ^ 2 * 49152 ^ 2 * 10 ^ 14) :
    √3 / 4 - √3 / 2 * Real.cos τ * ((val : ℝ) / 16384) ≤ (v : ℝ) / 10 ^ 7 := by
  have hcos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht := tan_le_of_le_ang h0 h6 h
  have ht0 : 0 ≤ Real.tan τ := (Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_pos])).le
  -- `1 ≤ cos² (1 + 3 (r / R)²)`
  have h1 : 1 ≤ Real.cos τ ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) := by
    have h2 : Real.tan τ ^ 2 ≤ 3 * ((r : ℝ) / 49152) ^ 2 := by
      calc Real.tan τ ^ 2 ≤ (√3 * ((r : ℝ) / 49152)) ^ 2 := pow_le_pow_left₀ ht0 ht 2
        _ = _ := by rw [mul_pow, h3]
    have h4 : Real.cos τ ^ 2 * (1 + Real.tan τ ^ 2) = 1 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
      linarith [Real.sin_sq_add_cos_sq τ]
    nlinarith [sq_nonneg (Real.cos τ)]
  have hc' : ((4330128 : ℝ) - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * (r : ℝ) ^ 2)) ≤ 3 * (val : ℝ) ^ 2 * 49152 ^ 2 * 10 ^ 14 := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    push_cast [Nat.cast_sub hv] at this
    linarith
  have hv' : (v : ℝ) ≤ 4330128 := by exact_mod_cast hv
  have key : ((4330128 : ℝ) - v) / 10 ^ 7 ≤ √3 / 2 * Real.cos τ * ((val : ℝ) / 16384) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have e1 : (√3 / 2 * Real.cos τ * ((val : ℝ) / 16384)) ^ 2 = 3 / 4 * Real.cos τ ^ 2 * ((val : ℝ) / 16384) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, h3]
      ring
    rw [e1]
    have hq : (0 : ℝ) < 1 + 3 * ((r : ℝ) / 49152) ^ 2 := by positivity
    have h5 : (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) ≤ 3 / 4 * ((val : ℝ) / 16384) ^ 2 := by
      have e2 : (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2) =
          ((4330128 : ℝ) - v) ^ 2 * (4 * 16384 ^ 2 * (49152 ^ 2 + 3 * (r : ℝ) ^ 2)) / (4 * 16384 ^ 2 * 49152 ^ 2 * 10 ^ 14) := by
        field_simp
      have e3 : 3 / 4 * ((val : ℝ) / 16384) ^ 2 = 3 * (val : ℝ) ^ 2 * 49152 ^ 2 * 10 ^ 14 / (4 * 16384 ^ 2 * 49152 ^ 2 * 10 ^ 14) := by
        field_simp
      rw [e2, e3]
      gcongr
    calc (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 ≤ (((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (Real.cos τ ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2)) :=
          le_mul_of_one_le_right (sq_nonneg _) h1
      _ = Real.cos τ ^ 2 * ((((4330128 : ℝ) - v) / 10 ^ 7) ^ 2 * (1 + 3 * ((r : ℝ) / 49152) ^ 2)) := by ring
      _ ≤ Real.cos τ ^ 2 * (3 / 4 * ((val : ℝ) / 16384) ^ 2) := by gcongr
      _ = _ := by ring
  have e4 : ((4330128 : ℝ) - v) / 10 ^ 7 = 4330128 / 10 ^ 7 - (v : ℝ) / 10 ^ 7 := by ring
  linarith [sqrt3_div_four_le]

/-- The distance of a division angle from a family's angle. -/
theorem dst_le {a b : ℕ} (h : 1 ≤ 2 * a + b) (r : ℕ) : |ang r - vecAngle a b| ≤ (dst a b r : ℝ) / 10 ^ 9 := by
  have hd : (0 : ℝ) < ((2 * a + b : ℕ) : ℝ) := by exact_mod_cast h
  have h1 := abs_gap_le (S := 100) (p := b * 49152) (q := r * (2 * a + b)) (m := 49152 * (2 * a + b)) (by norm_num) (by omega)
  have e1 : ((r * (2 * a + b) : ℕ) : ℝ) / ((49152 * (2 * a + b) : ℕ) : ℝ) = (r : ℝ) / 49152 := by
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp
    norm_num
  have e2 : ((b * 49152 : ℕ) : ℝ) / ((49152 * (2 * a + b) : ℕ) : ℝ) = (b : ℝ) / (2 * a + b) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    push_cast at hd ⊢
    field_simp
  rw [e1, e2] at h1
  calc _ ≤ _ := h1
    _ = _ := by
      rw [dst]
      norm_num

/-- **The tests are sound**: at a good tilt some wall costs at most the step function. -/
theorem certGood_sound (hF : ∀ i, FamOK i) {τ : ℝ} (hG : GoodTilt τ) (h0 : 0 < τ) (h6 : τ < π / 6)
    (hne : ∀ i, τ ≠ vecAngle (fam i).1 (fam i).2.1) :
    ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true → (∀ c ∈ cellsOf r0 L, CellCost 16384 49152 c.1 c.2.1 c.2.2) → ang r0 < τ → τ ≤ ang (endR r0 L) →
      ∃ c ∈ wallCosts τ, c ≤ stepA L τ
  | [], r0, _, _, h1, h2 => absurd h2 (not_le.2 h1)
  | p :: t, r0, hL, hE, h1, h2 => by
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at hL
    obtain ⟨-, hp, ht⟩ := hL
    rw [stepA]
    split_ifs with h
    · rw [chk] at hp
      by_cases hs : p.src = 0
      · -- a list cell
        rw [hs] at hp
        simp only [Nat.beq, cond_true, Bool.and_eq_true] at hp
        have hm : CellCost 16384 49152 r0 p.r p.val := hE (r0, p.r, p.val) (by simp [cellsOf, hs])
        have h3 : (0 : ℝ) < √3 := by positivity
        obtain ⟨c, hc, hle⟩ := hm τ hG h0 h6 (by
            rw [le_div_iff₀ h3]
            push_cast
            linarith [le_tan_of_ang_le h0 h6 h1.le]) (by
            rw [div_le_iff₀ h3]
            push_cast
            linarith [tan_le_of_le_ang h0 h6 h])
        refine ⟨c, hc, hle.trans ?_⟩
        exact_mod_cast list_value h0 h6 h (Nat.le_of_ble_eq_true hp.1) (Nat.le_of_ble_eq_true hp.2)
      · -- a family
        have hs' : Nat.beq p.src 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]
          exact hs
        rw [hs', cond_false] at hp
        simp only [Bool.and_eq_true] at hp
        generalize hi : p.src - 1 = i at hp
        have hf := hF i
        have hn := hne i
        unfold FamOK at hf
        generalize fam i = q at hp hf hn
        obtain ⟨a, b, F, C, X⟩ := q
        obtain ⟨p1, p2, p3⟩ := hp
        have p1 := Nat.le_of_ble_eq_true p1
        have p2 := Nat.le_of_ble_eq_true p2
        have p3 := Nat.le_of_ble_eq_true p3
        dsimp only at p1 p2 p3 hf hn
        set x := max (dst a b r0) (dst a b p.r) with hx
        have d0 : |ang r0 - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := (dst_le p1 r0).trans (by gcongr; exact le_max_left _ _)
        have d1 : |ang p.r - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := (dst_le p1 p.r).trans (by gcongr; exact le_max_right _ _)
        have hd : |τ - vecAngle a b| ≤ (x : ℝ) / 10 ^ 9 := by
          rw [abs_le] at d0 d1 ⊢
          constructor <;> linarith [d0.1, d1.2]
        have p2' : (x : ℝ) ≤ X * 10 ^ 4 := by exact_mod_cast p2
        have p3' : (F : ℝ) * 10 ^ 4 + C * x ≤ p.v * 10 ^ 4 := by exact_mod_cast p3
        obtain ⟨c, hc, hle⟩ := hf τ hG (abs_pos.2 (sub_ne_zero.2 hn)) (hd.trans (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith))
        refine ⟨c, hc, hle.trans ?_⟩
        have hC : (0 : ℝ) ≤ (C : ℝ) / 100 := by positivity
        calc _ ≤ (F : ℝ) / 10 ^ 7 + C / 100 * ((x : ℝ) / 10 ^ 9) := by gcongr
          _ = ((F : ℝ) * 10 ^ 4 + C * x) / 10 ^ 11 := by ring
          _ ≤ (p.v * 10 ^ 4) / 10 ^ 11 := by gcongr
          _ = _ := by ring
    · refine certGood_sound hF hG h0 h6 hne t p.r ht (fun c hc => hE c ?_) (not_le.1 h) h2
      rw [cellsOf]
      cases Nat.beq p.src 0
      · exact hc
      · exact List.mem_cons_of_mem _ hc

/- ### The integral -/

/-- The integral of `(stepA - c / 10⁷)⁺` in units `10⁻¹⁹`, rounded up. -/
def tot (c : ℕ) : ℕ → List Pc → ℕ
  | _, [] => 0
  | r0, p :: t => gap 100000 r0 p.r 49152 * (p.v - c) + tot c p.r t

theorem le_endR : ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true → r0 ≤ endR r0 L
  | [], _, _ => le_rfl
  | p :: t, r0, h => by
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at h
    have h1 : r0 < p.r := by simpa [Nat.blt_eq] using h.1
    exact h1.le.trans (le_endR t p.r h.2.2)

theorem int_step (c : ℕ) : ∀ (L : List Pc) (r0 : ℕ), certGood r0 L = true →
    IntervalIntegrable (fun x => max (stepA L x - (c : ℝ) / 10 ^ 7) 0) volume (ang r0) (ang (endR r0 L)) ∧
      ∫ x in (ang r0)..(ang (endR r0 L)), max (stepA L x - (c : ℝ) / 10 ^ 7) 0 ≤ (tot c r0 L : ℝ) / 10 ^ 19
  | [], r0, _ => by
    simp [endR, tot]
  | p :: t, r0, h => by
    have h' := h
    rw [certGood, Bool.and_eq_true, Bool.and_eq_true] at h'
    have h1 : r0 < p.r := by simpa [Nat.blt_eq] using h'.1
    obtain ⟨i1, i2⟩ := int_step c t p.r h'.2.2
    have hab : ang r0 ≤ ang p.r := (ang_strictMono h1).le
    have hbd : ang p.r ≤ ang (endR p.r t) := ang_strictMono.monotone (le_endR t p.r h'.2.2)
    set A : ℝ := max ((p.v : ℝ) / 10 ^ 7 - (c : ℝ) / 10 ^ 7) 0 with hA
    have e1 : Set.EqOn (fun _ => A) (fun x => max (stepA (p :: t) x - (c : ℝ) / 10 ^ 7) 0) (Set.uIoc (ang r0) (ang p.r)) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      simp only [stepA, if_pos hx.2, hA]
    have e2 : Set.EqOn (fun x => max (stepA t x - (c : ℝ) / 10 ^ 7) 0) (fun x => max (stepA (p :: t) x - (c : ℝ) / 10 ^ 7) 0)
        (Set.uIoc (ang p.r) (ang (endR p.r t))) := by
      intro x hx
      rw [Set.uIoc_of_le hbd] at hx
      simp only [stepA, if_neg (not_le.2 hx.1)]
    have j1 := (intervalIntegrable_const (μ := volume) (a := ang r0) (b := ang p.r) (c := A)).congr e1
    have j2 := i1.congr e2
    refine ⟨j1.trans j2, ?_⟩
    rw [endR, ← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e1),
      ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e2), intervalIntegral.integral_const, tot]
    have hw := gap_le (S := 100000) (m := 49152) (by norm_num) (by norm_num) h1.le
    have hA' : A = ((p.v - c : ℕ) : ℝ) / 10 ^ 7 := by
      rw [hA, ← sub_div]
      rcases le_total c p.v with h2 | h2
      · have h3 : (c : ℝ) ≤ p.v := by exact_mod_cast h2
        rw [Nat.cast_sub h2, max_eq_left (div_nonneg (by linarith) (by positivity))]
      · have h3 : (p.v : ℝ) ≤ c := by exact_mod_cast h2
        rw [Nat.sub_eq_zero_of_le h2, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
        simp
    have hA0 : 0 ≤ A := le_max_right _ _
    have hw' : ang p.r - ang r0 ≤ (gap 100000 r0 p.r 49152 : ℝ) / 10 ^ 12 := by
      refine le_trans (by simpa [ang] using hw) (le_of_eq ?_)
      norm_num
    rw [smul_eq_mul]
    calc _ ≤ (gap 100000 r0 p.r 49152 : ℝ) / 10 ^ 12 * A + (tot c p.r t : ℝ) / 10 ^ 19 := by gcongr
      _ = _ := by
        rw [hA']
        push_cast
        ring

end

end E99Hoop.Cert
