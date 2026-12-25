module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Cert.RealsArc

@[expose] public section

/-!
# The links: the recipes of a level are those of the rows of its panels (for S02's `LinkStmt`)

`Dc` times S04's test of a pair of rows is the sum of the three recipes: the side at the apex on one hand depends on one node only, on the other hand too, the far side on both.
A side is read off by its start and its half arc modulo whole turns (`isSd`), so everything rests on the period `2π` of `Gs`. A third recipe that is shared by all pairs `ctlN j`,
`ctlN k` with the same `j + k` is the one of the pair `ctlN c`, `ctlN ks` turned by `s` turns, `s·st = 2g(k - ks)`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S18

open E99Hoop.PairCert hiding lenL
open E99Hoop.Sound E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev

noncomputable section

namespace Lnk

/- ### `Gs` and whole turns -/

theorem sideVal_int (ws : List WaveCoef) (m : ℝ²) (t B : ℝ) (k : ℤ) : sideVal ws m (t + k * (2 * π)) B = sideVal ws m t B := by
  have st : ∀ (x : ℝ) (y : ℝ²), stepU ws (x + k * (2 * π)) y = stepU ws x y := fun x y => by rw [stepU, stepU, e_add_int_two_pi]
  simp only [sideVal, show t + k * (2 * π) + B = t + B + k * (2 * π) by ring, show t + k * (2 * π) - B = t - B + k * (2 * π) by ring, st, e_add_int_two_pi]

/-- `Gs` has the period `2π` in both ends together. -/
theorem gs_int (ws : List WaveCoef) (O : ℝ²) (R u v : ℝ) (k : ℤ) : S04.Gs ws O R (u + k * (2 * π)) (v + k * (2 * π)) = S04.Gs ws O R u v := by
  rw [S04.Gs, S04.Gs, show v + k * (2 * π) - (u + k * (2 * π)) = v - u by ring, show (u + k * (2 * π) + (v + k * (2 * π))) / 2 = (u + v) / 2 + k * (2 * π) by ring,
    e_add_int_two_pi, show (u + v) / 2 + k * (2 * π) + π / 2 = (u + v) / 2 + π / 2 + k * (2 * π) by ring, sideVal_int]

/-- The side that starts at `u` (units, at the turn 0) and has the half arc `A`, at the turn `t`. -/
def val (ws : List WaveCoef) (O : ℝ²) (R : ℝ) (n u A : ℕ) (t : ℤ) : ℝ := S04.Gs ws O R (2 * π / n * t + ang u) (2 * π / n * t + ang u + 2 * ang A)

theorem turn {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {p r u : ℕ} (h : (p + r * st) % 12582912 = u % 12582912) :
    ∃ k : ℤ, 2 * π / (n : ℝ) * (r : ℝ) + ang p = ang u + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 (show Nat.ModEq 12582912 (p + r * st) u from h)
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have e1 : (n : ℝ) * (st : ℝ) = 12582912 := by exact_mod_cast hst
  have e2 : (u : ℝ) - ((p : ℝ) + (r : ℝ) * (st : ℝ)) = 12582912 * (k : ℝ) := by exact_mod_cast hk
  have e4 : 2 * π / (n : ℝ) * (r : ℝ) = π / 6 * ((r : ℝ) * (st : ℝ) / 2 ^ 20) := by
    rw [div_mul_eq_mul_div, div_eq_iff hn']
    linear_combination (-(π * (r : ℝ) / (6 * 2 ^ 20))) * e1
  refine ⟨-k, ?_⟩
  rw [e4, ang, ang]
  push_cast
  linear_combination (-(π / (6 * 2 ^ 20))) * e2

theorem isSd_val (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {i r u A : ℕ}
    (h : isSd st sds i r u A = true) (t : ℤ) : sdG ws O R n (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩) (t + (r : ℤ)) = val ws O R n u A t := by
  unfold isSd at h
  rw [nthL_eq] at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).A = A := Nat.eq_of_beq_eq_true h1
  obtain ⟨k, hk⟩ := turn hn hst (p := (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1) (r := r) (u := u) (Nat.eq_of_beq_eq_true h2)
  have e : 2 * π / (n : ℝ) * ((t + (r : ℤ) : ℤ) : ℝ) + ang (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 = 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) := by
    push_cast
    linear_combination hk
  rw [sdG, val, h1', e, show 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) + 2 * ang A = 2 * π / (n : ℝ) * (t : ℝ) + ang u + 2 * ang A + k * (2 * π) by ring, gs_int]

/-- The same start in another place: `s` turns more. -/
theorem val_shift (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {p s u : ℕ} (h : p + s * st = u) (A : ℕ) (t : ℤ) :
    val ws O R n p A (t + (s : ℤ)) = val ws O R n u A t := by
  obtain ⟨k, hk⟩ := turn hn hst (p := p) (r := s) (u := u) (by rw [h])
  have e : 2 * π / (n : ℝ) * ((t + (s : ℤ) : ℤ) : ℝ) + ang p = 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) := by
    push_cast
    linear_combination hk
  rw [val, val, e, show 2 * π / (n : ℝ) * (t : ℝ) + ang u + k * (2 * π) + 2 * ang A = 2 * π / (n : ℝ) * (t : ℝ) + ang u + 2 * ang A + k * (2 * π) by ring, gs_int]

/- ### Rows -/

/-- The signed numerator. -/
def sz (b : Bool) (v : ℕ) : ℝ := if b then -(v : ℝ) else v

/-- `Σ (signed numerator)·F(node)`. -/
def rs (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) : ℝ := (l.map fun t : ℕ × Bool × ℕ => sz t.2.1 t.2.2 * F t.1).sum

theorem rs_nil (F : ℕ → ℝ) : rs [] F = 0 := rfl

theorem rs_cons (t : ℕ × Bool × ℕ) (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) : rs (t :: l) F = sz t.2.1 t.2.2 * F t.1 + rs l F := by
  rw [rs, List.map_cons, List.sum_cons, rs]

theorem rs_add (l : List (ℕ × Bool × ℕ)) (F G : ℕ → ℝ) : rs l (fun j => F j + G j) = rs l F + rs l G := by
  induction l with
  | nil => simp only [rs_nil, add_zero]
  | cons t l ih =>
    rw [rs_cons, rs_cons, rs_cons, ih]
    ring

theorem rs_mul (l : List (ℕ × Bool × ℕ)) (F : ℕ → ℝ) (c : ℝ) : rs l (fun j => F j * c) = rs l F * c := by
  induction l with
  | nil => simp only [rs_nil, zero_mul]
  | cons t l ih =>
    rw [rs_cons, rs_cons, ih]
    ring

theorem rs_congr {l : List (ℕ × Bool × ℕ)} {F G : ℕ → ℝ} (h : ∀ t ∈ l, F t.1 = G t.1) : rs l F = rs l G := by
  rw [rs, rs, List.map_congr_left fun t ht => by rw [h t ht]]

/-- S04's row. -/
def toRow (r : RowN) : S04.Row := ⟨r.D, r.l.map fun t : ℕ × Bool × ℕ => ((t.1 : ℤ), if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ))⟩

theorem app_row (r : RowN) (f : ℤ → ℝ) : (toRow r).app f = rs r.l (fun j => f (j : ℤ)) / (r.D : ℝ) := by
  have e : ((r.l.map fun t : ℕ × Bool × ℕ => ((t.1 : ℤ), if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ))).map fun p : ℤ × ℤ => (p.2 : ℝ) * f p.1) =
      r.l.map fun t : ℕ × Bool × ℕ => sz t.2.1 t.2.2 * f (t.1 : ℤ) := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    show ((if t.2.1 then -(t.2.2 : ℤ) else (t.2.2 : ℤ) : ℤ) : ℝ) * f (t.1 : ℤ) = _
    rw [sz]
    split_ifs <;> push_cast <;> rfl
  rw [S04.Row.app, rs]
  show ((r.l.map _).map _).sum / _ = _
  rw [e]
  rfl

/-- The loop of `rowOK`. -/
def bal (l : List (ℕ × Bool × ℕ)) : ℕ → ℕ → Bool :=
  @List.rec (Prod Nat (Prod Bool Nat)) (fun _ => Nat → Nat → Bool) (fun a b => Nat.beq a b)
    (fun t _ ih a b => @Bool.rec (fun _ => Bool) (ih (Nat.add a t.2.2) b) (ih a (Nat.add b t.2.2)) t.2.1) l

theorem bal_sum : ∀ (l : List (ℕ × Bool × ℕ)) (a b : ℕ), bal l a b = true → (a : ℝ) + rs l (fun _ => 1) = b := by
  intro l
  induction l with
  | nil =>
    intro a b h
    have h' : a = b := Nat.eq_of_beq_eq_true h
    rw [h', rs_nil, add_zero]
  | cons t l ih =>
    obtain ⟨i, s, v⟩ := t
    intro a b h
    cases s with
    | false =>
      have k := ih (a + v) b h
      push_cast at k
      rw [rs_cons, ← k]
      simp only [sz, Bool.false_eq_true, if_false]
      ring
    | true =>
      have k := ih a (b + v) h
      push_cast at k
      rw [rs_cons]
      simp only [sz, if_true]
      linear_combination k

theorem rowOK_sum {r : RowN} (h : rowOK r = true) : 0 < (r.D : ℝ) ∧ ∀ c : ℝ, rs r.l (fun _ => c) = r.D * c := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : 1 ≤ r.D := Nat.le_of_ble_eq_true h1
  have k := bal_sum r.l 0 r.D h2
  rw [Nat.cast_zero, zero_add] at k
  refine ⟨by exact_mod_cast h1', fun c => ?_⟩
  have e := rs_mul r.l (fun _ => 1) c
  simp only [one_mul] at e
  rw [e, k]

/- ### Recipes -/

theorem eq_of_eqB {a b : Bool} (h : eqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem recR_cons (f : ℕ → ℤ → ℝ) (τ : Tm) (r : List Tm) (t : ℤ) : recR f (τ :: r) t = (τ.z : ℝ) * f τ.i (t + τ.r) + recR f r t := by
  rw [recR, List.map_cons, List.sum_cons, recR]

theorem recR_ct (F : ℕ → ℤ → ℝ) (r : List Tm) (t : ℤ) : recR (fun i => ctR (F i)) r t = ctR (recR F r) t := by
  induction r with
  | nil => simp [recR, ctR]
  | cons τ r ih =>
    rw [recR_cons, ih]
    simp only [ctR, recR_cons]
    rw [show t + (τ.r : ℤ) - 1 = t - 1 + τ.r by ring, show t + (τ.r : ℤ) + 1 = t + 1 + τ.r by ring]
    ring

theorem z_eq {τ : Tm} {b : Bool} {w v : ℕ} (h1 : eqB τ.ng b = true) (h2 : Nat.beq τ.w (Nat.mul w v) = true) : (τ.z : ℝ) = w * sz b v := by
  have h2' : τ.w = w * v := Nat.eq_of_beq_eq_true h2
  rw [Tm.z, eq_of_eqB h1, h2', sz]
  split_ifs <;> push_cast <;> ring

section Sides

variable (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) (sds : List Sd)

/-- The sides of the level. -/
def sdf (n : ℕ) (i : ℕ) : ℤ → ℝ := sdG ws O R n (sds.getD i ⟨0, 0, 0, 0, 0, 0⟩)

include hn hst in
theorem lnk1_sum {w : ℕ} {u A : ℕ → ℕ} : ∀ {r : List Tm} {l : List (ℕ × Bool × ℕ)}, lnk1 st sds w u A r l = true →
    ∀ t : ℤ, recR (sdf ws O R sds n) r t = w * rs l fun k => val ws O R n (u k) (A k) t := by
  intro r
  induction r with
  | nil =>
    intro l h t
    cases l with
    | nil => simp [recR, rs_nil]
    | cons e l => exact absurd h Bool.false_ne_true
  | cons τ r ih =>
    intro l h t
    cases l with
    | nil => exact absurd h Bool.false_ne_true
    | cons e l =>
      have h' : andB (andB (andB (eqB τ.ng e.2.1) (Nat.beq τ.w (Nat.mul w e.2.2))) (isSd st sds τ.i τ.r (u e.1) (A e.1))) (lnk1 st sds w u A r l) = true := h
      obtain ⟨h1, h2⟩ := andB_iff.1 h'
      obtain ⟨h3, h4⟩ := andB_iff.1 h1
      obtain ⟨h5, h6⟩ := andB_iff.1 h3
      rw [recR_cons, rs_cons, ih h2 t, z_eq h5 h6, sdf, isSd_val ws O R hn hst h4 t]
      ring

include hn hst in
theorem lnk2_sum {w al g s : ℕ} : ∀ {r : List Tm} {l : List ((ℕ × ℕ) × (Bool × ℕ))}, lnk2 st al g sds w s r l = true →
    (∀ e ∈ l, 2 * al + (e.1.1 + e.1.2) * g ≤ 6291456) ∧ ∀ t : ℤ, recR (sdf ws O R sds n) r (t + (s : ℤ)) =
      w * (l.map fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t).sum := by
  intro r
  induction r with
  | nil =>
    intro l h
    cases l with
    | nil => exact ⟨fun e he => absurd he List.not_mem_nil, fun t => by simp [recR]⟩
    | cons e l => exact absurd h Bool.false_ne_true
  | cons τ r ih =>
    intro l h
    cases l with
    | nil => exact absurd h Bool.false_ne_true
    | cons e l =>
      have h' : andB (andB (andB (eqB τ.ng e.2.1) (Nat.beq τ.w (Nat.mul w e.2.2))) (andB (Nat.ble (Nat.add (Nat.mul 2 al) (Nat.mul (Nat.add e.1.1 e.1.2) g)) 6291456)
          (isSd st sds τ.i (Nat.add τ.r s) (posP al g e.1.2) (arcV al g (Nat.add e.1.1 e.1.2))))) (lnk2 st al g sds w s r l) = true := h
      obtain ⟨h1, h2⟩ := andB_iff.1 h'
      obtain ⟨h3, h4⟩ := andB_iff.1 h1
      obtain ⟨h5, h6⟩ := andB_iff.1 h3
      obtain ⟨h7, h8⟩ := andB_iff.1 h4
      obtain ⟨i1, i2⟩ := ih h2
      refine ⟨fun e' he' => ?_, fun t => ?_⟩
      · rcases List.mem_cons.1 he' with rfl | hm
        · exact Nat.le_of_ble_eq_true h7
        · exact i1 e' hm
      · have h9 : sdG ws O R n (sds.getD τ.i ⟨0, 0, 0, 0, 0, 0⟩) (t + ((Nat.add τ.r s : ℕ) : ℤ)) = val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t :=
          isSd_val ws O R hn hst h8 t
        have h10 : t + (s : ℤ) + (τ.r : ℤ) = t + ((Nat.add τ.r s : ℕ) : ℤ) := by
          show t + (s : ℤ) + (τ.r : ℤ) = t + ((τ.r + s : ℕ) : ℤ)
          push_cast
          ring
        rw [recR_cons, i2 t, z_eq h5 h6, sdf, h10, h9, List.map_cons, List.sum_cons]
        show _ = (w : ℝ) * (sz e.2.1 e.2.2 * val ws O R n (posP al g e.1.2) (arcV al g (e.1.1 + e.1.2)) t + _)
        ring

end Sides

/- ### Products of rows -/

/-- The sign of a product. -/
def bx (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b (@Bool.rec (fun _ => Bool) true false b) a

theorem sz_bx (a b : Bool) (x y : ℕ) : sz (bx a b) (x * y) = sz a x * sz b y := by
  cases a <;> cases b <;> simp [sz, bx]

theorem flat_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = _
    rw [ih, appL_eq, List.flatten_cons]

theorem prodN_eq (r s : RowN) : prodN r s = (r.l.map fun t : ℕ × Bool × ℕ => s.l.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).flatten := by
  rw [prodN, flat_eq, mapL_eq]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [mapL_eq]
  rfl

theorem prod_sum (G : ℕ → ℕ → ℝ) (m : List (ℕ × Bool × ℕ)) : ∀ l : List (ℕ × Bool × ℕ),
    ((l.map fun t : ℕ × Bool × ℕ => m.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).flatten.map
      fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * G e.1.1 e.1.2).sum = rs l fun j => rs m fun k => G j k := by
  intro l
  induction l with
  | nil => rfl
  | cons t l ih =>
    have e : ((m.map fun u : ℕ × Bool × ℕ => ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2))).map fun e : (ℕ × ℕ) × (Bool × ℕ) => sz e.2.1 e.2.2 * G e.1.1 e.1.2).sum =
        sz t.2.1 t.2.2 * rs m fun k => G t.1 k := by
      clear ih
      induction m with
      | nil => simp [rs_nil]
      | cons u m ih' =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih', rs_cons]
        show sz (bx t.2.1 u.2.1) (t.2.2 * u.2.2) * G t.1 u.1 + _ = _
        rw [sz_bx]
        ring
    rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih, e, rs_cons]

/-- What a third recipe has to give: `w₂·ρ·σ` of the far side. -/
structure VOK (ws : List WaveCoef) (O : ℝ²) (R : ℝ) (n : ℕ) (sds : List Sd) (al g Dc s w : ℕ) (r : List Tm) (ρ σ : RowN) : Prop where
  den : w * (ρ.D * σ.D) = Dc
  arc : ∀ t ∈ ρ.l, ∀ u ∈ σ.l, 2 * al + (t.1 + u.1) * g ≤ 6291456
  sum : ∀ t : ℤ, recR (sdf ws O R sds n) r (t + (s : ℤ)) = w * rs ρ.l fun j => rs σ.l fun k => val ws O R n (posP al g k) (arcV al g (j + k)) t

theorem lnkV_ok (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {al g Dc s : ℕ} {r : List Tm} {ρ σ : RowN}
    (h : lnkV st al g Dc sds s r ρ σ = true) : VOK ws O R n sds al g Dc s (Dc / (ρ.D * σ.D)) r ρ σ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := lnk2_sum ws O R hn hst sds h2
  refine ⟨Nat.eq_of_beq_eq_true h1, fun t ht u hu => ?_, fun t => ?_⟩
  · refine h3 ((t.1, u.1), (bx t.2.1 u.2.1, t.2.2 * u.2.2)) ?_
    rw [prodN_eq]
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, List.mem_map.2 ⟨u, hu, rfl⟩⟩
  · rw [h4 t, prodN_eq, prod_sum fun j k => val ws O R n (posP al g k) (arcV al g (j + k)) t]
    rfl

theorem rs_ctl (i : ℕ) (F : ℕ → ℝ) : rs (ctlN i).l F = -F (i - 1) + 8 * F i - F (i + 1) := by
  show rs [(i - 1, true, 1), (i, false, 8), (i + 1, true, 1)] F = _
  rw [rs_cons, rs_cons, rs_cons, rs_nil]
  simp only [sz, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring

/-- **The shared recipe:** the one of `ctlN c`, `ctlN ks` serves the pair `ctlN j`, `ctlN k` with `j + k = c + ks`, turned by `s`, `s·st = 2g(k - ks)`. -/
theorem shared (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {sds : List Sd} {al g Dc s w c ks j k : ℕ} {r : List Tm}
    (h : VOK ws O R n sds al g Dc 0 w r (ctlN c) (ctlN ks)) (hc : 1 ≤ c) (hks : 1 ≤ ks) (hj : 1 ≤ j) (hk : ks ≤ k) (hs : j + k = c + ks)
    (ht : s * st = 2 * g * (k - ks)) : VOK ws O R n sds al g Dc s w r (ctlN j) (ctlN k) := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at ht
  have hcj : c = j + δ := by omega
  subst hcj
  -- one node of the far side
  have key : ∀ (a b a' b' : ℕ) (t : ℤ), a + b = a' + b' → b' = b + δ →
      val ws O R n (posP al g b) (arcV al g (a + b)) (t + (s : ℤ)) = val ws O R n (posP al g b') (arcV al g (a' + b')) t := by
    intro a b a' b' t e1 e2
    rw [e1]
    refine val_shift ws O R hn hst ?_ _ t
    show 2 * (al + b * g) + s * st = 2 * (al + b' * g)
    rw [ht, e2]
    ring
  refine ⟨h.den, fun t ht' u hu => ?_, fun t => ?_⟩
  · -- the nodes have the same sums
    have e : ∀ x ∈ (ctlN j).l, x.1 = j - 1 ∨ x.1 = j ∨ x.1 = j + 1 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx List.not_mem_nil
    have e' : ∀ x ∈ (ctlN (ks + δ)).l, x.1 = ks + δ - 1 ∨ x.1 = ks + δ ∨ x.1 = ks + δ + 1 := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx List.not_mem_nil
    have top := h.arc (j + δ + 1, true, 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (ks + 1, true, 1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have le : t.1 + u.1 ≤ j + δ + 1 + (ks + 1) := by
      rcases e t ht' with a | a | a <;> rcases e' u hu with b | b | b <;> omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right g le) _).trans top
  · have h1 := h.sum (t + (s : ℤ))
    rw [Nat.cast_zero, add_zero] at h1
    rw [h1]
    simp only [rs_ctl]
    rw [key (j + δ - 1) (ks - 1) (j - 1) (ks + δ - 1) t (by omega) (by omega), key (j + δ - 1) ks (j - 1) (ks + δ) t (by omega) (by omega),
      key (j + δ - 1) (ks + 1) (j - 1) (ks + δ + 1) t (by omega) (by omega), key (j + δ) (ks - 1) j (ks + δ - 1) t (by omega) (by omega),
      key (j + δ) ks j (ks + δ) t (by omega) (by omega), key (j + δ) (ks + 1) j (ks + δ + 1) t (by omega) (by omega),
      key (j + δ + 1) (ks - 1) (j + 1) (ks + δ - 1) t (by omega) (by omega), key (j + δ + 1) ks (j + 1) (ks + δ) t (by omega) (by omega),
      key (j + δ + 1) (ks + 1) (j + 1) (ks + δ + 1) t (by omega) (by omega)]

/- ### One test -/

theorem ctl_ctR (f : ℤ → ℝ) (t : ℤ) : (S04.Row.ctl t).app f = ctR f t := by
  simp only [S04.Row.app, S04.Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ctR]
  push_cast
  ring

theorem ang_cast (x : ℕ) : ang x = π / 6 * ((x : ℝ) / 2 ^ 20) := rfl

/-- A value on the grid is the sum of its three sides. -/
theorem fI_eq (ws : List WaveCoef) (O : ℝ²) {a g n j k : ℕ} (h : 2 * (1048576 + a) + (j + k) * g ≤ 6291456) (t : ℤ) :
    S04.fI ws O (π / 6 + ang a) 0 n g t (j : ℤ) (k : ℤ) = val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t +
      val ws O (circR (π / 6 + ang a)) n (posP (1048576 + a) g k) (arcV (1048576 + a) g (j + k)) t +
      val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t := by
  have hj : 2 * (1048576 + a + j * g) ≤ 12582912 := by
    have h1 : (j + k) * g = j * g + k * g := Nat.add_mul j k g
    omega
  have c1 : ((arcP (1048576 + a) g k : ℕ) : ℝ) = 1048576 + a + k * g := by
    show ((1048576 + a + k * g : ℕ) : ℝ) = _
    push_cast
    ring
  have c1' : ((arcP (1048576 + a) g j : ℕ) : ℝ) = 1048576 + a + j * g := by
    show ((1048576 + a + j * g : ℕ) : ℝ) = _
    push_cast
    ring
  have c2 : ((posP (1048576 + a) g k : ℕ) : ℝ) = 2 * (1048576 + a + k * g) := by
    show ((2 * (1048576 + a + k * g) : ℕ) : ℝ) = _
    push_cast
    ring
  have c3 : ((arcV (1048576 + a) g (j + k) : ℕ) : ℝ) = 6291456 - (2 * (1048576 + a) + (j + k) * g) := by
    show ((6291456 - (2 * (1048576 + a) + (j + k) * g) : ℕ) : ℝ) = _
    rw [Nat.cast_sub h]
    push_cast
    ring
  have c4 : ((posM (1048576 + a) g j : ℕ) : ℝ) = 12582912 - 2 * (1048576 + a + j * g) := by
    show ((12582912 - 2 * (1048576 + a + j * g) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [S04.fI, S04.fL, val, val, val]
  set τ : ℝ := 2 * π / (n : ℝ) * (t : ℝ)
  have p1 : (0 : ℝ) + τ = τ + ang 0 := by rw [ang_cast]; push_cast; ring
  have p2 : (0 : ℝ) + τ + 2 * (π / 6 + ang a) + 2 * ang g * ((k : ℤ) : ℝ) = τ + ang 0 + 2 * ang (arcP (1048576 + a) g k) := by
    rw [ang_cast 0, ang_cast (arcP _ _ _), c1, ang_cast a, ang_cast g]
    push_cast
    ring
  have p3 : (0 : ℝ) + τ + 2 * (π / 6 + ang a) + 2 * ang g * ((k : ℤ) : ℝ) = τ + ang (posP (1048576 + a) g k) := by
    rw [ang_cast (posP _ _ _), c2, ang_cast a, ang_cast g]
    push_cast
    ring
  have p4 : (0 : ℝ) + τ - 2 * (π / 6 + ang a) - 2 * ang g * ((j : ℤ) : ℝ) + 2 * π = τ + ang (posP (1048576 + a) g k) + 2 * ang (arcV (1048576 + a) g (j + k)) := by
    rw [ang_cast (posP _ _ _), ang_cast (arcV _ _ _), c2, c3, ang_cast a, ang_cast g]
    push_cast
    ring
  have p5 : τ + ang (posM (1048576 + a) g j) = (0 : ℝ) + τ - 2 * (π / 6 + ang a) - 2 * ang g * ((j : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (2 * π) := by
    rw [ang_cast (posM _ _ _), c4, ang_cast a, ang_cast g]
    push_cast
    ring
  have p6 : τ + ang (posM (1048576 + a) g j) + 2 * ang (arcP (1048576 + a) g j) = (0 : ℝ) + τ + ((1 : ℤ) : ℝ) * (2 * π) := by
    rw [ang_cast (posM _ _ _), ang_cast (arcP _ _ _), c4, c1']
    push_cast
    ring
  rw [p6, p5, gs_int, ← p4, ← p3, ← p2, ← p1]

/-- **`Dc` times a test is the sum of its three recipes.** -/
theorem star (ws : List WaveCoef) (O : ℝ²) {a g n Dc s w w₁ w₂ : ℕ} {sds : List Sd} {rP rM rV : List Tm} {ρ σ : RowN} (hρ : rowOK ρ = true) (hσ : rowOK σ = true)
    (e₁ : w₁ * σ.D = Dc) (e₂ : w₂ * ρ.D = Dc)
    (hP : ∀ t : ℤ, recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP t = w₁ * rs σ.l fun k => val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t)
    (hM : ∀ t : ℤ, recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM t =
      w₂ * rs ρ.l fun j => val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t)
    (hV : VOK ws O (circR (π / 6 + ang a)) n sds (1048576 + a) g Dc s w rV ρ σ) (t : ℤ) :
    (Dc : ℝ) * S04.testVal ws O (π / 6 + ang a) 0 n g (toRow ρ) (toRow σ) t = ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP) t +
      ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM) t + ctR (recR (sdf ws O (circR (π / 6 + ang a)) sds n) rV) (t + (s : ℤ)) := by
  obtain ⟨dρ, sρ⟩ := rowOK_sum hρ
  obtain ⟨dσ, sσ⟩ := rowOK_sum hσ
  have f₁ : (w₁ : ℝ) * (σ.D : ℝ) = Dc := by exact_mod_cast e₁
  have f₂ : (w₂ : ℝ) * (ρ.D : ℝ) = Dc := by exact_mod_cast e₂
  have f₃ : (w : ℝ) * ((ρ.D : ℝ) * (σ.D : ℝ)) = Dc := by exact_mod_cast hV.den
  have g₁ : (w : ℝ) * (ρ.D : ℝ) = w₁ := mul_right_cancel₀ dσ.ne' (by linear_combination f₃ - f₁)
  have g₂ : (w : ℝ) * (σ.D : ℝ) = w₂ := mul_right_cancel₀ dρ.ne' (by linear_combination f₃ - f₂)
  have core : ∀ t' : ℤ, (Dc : ℝ) * ((toRow ρ).app fun j : ℤ => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' j k) =
      recR (sdf ws O (circR (π / 6 + ang a)) sds n) rP t' + recR (sdf ws O (circR (π / 6 + ang a)) sds n) rM t' +
        recR (sdf ws O (circR (π / 6 + ang a)) sds n) rV (t' + (s : ℤ)) := by
    intro t'
    rw [hP, hM, hV.sum, app_row]
    set P : ℕ → ℝ := fun k => val ws O (circR (π / 6 + ang a)) n 0 (arcP (1048576 + a) g k) t'
    set M : ℕ → ℝ := fun j => val ws O (circR (π / 6 + ang a)) n (posM (1048576 + a) g j) (arcP (1048576 + a) g j) t'
    set V : ℕ → ℕ → ℝ := fun j k => val ws O (circR (π / 6 + ang a)) n (posP (1048576 + a) g k) (arcV (1048576 + a) g (j + k)) t'
    show (Dc : ℝ) * (rs ρ.l (fun j => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' (j : ℤ) k) / (ρ.D : ℝ)) =
      w₁ * rs σ.l P + w₂ * rs ρ.l M + w * rs ρ.l fun j => rs σ.l (V j)
    have c1 : rs ρ.l (fun j => (toRow σ).app fun k : ℤ => S04.fI ws O (π / 6 + ang a) 0 n g t' (j : ℤ) k) =
        rs ρ.l fun j => (rs σ.l P + rs σ.l (V j) + σ.D * M j) * (σ.D : ℝ)⁻¹ := by
      refine rs_congr fun x hx => ?_
      rw [app_row, div_eq_mul_inv]
      congr 1
      have c2 : rs σ.l (fun k => S04.fI ws O (π / 6 + ang a) 0 n g t' (x.1 : ℤ) (k : ℤ)) = rs σ.l fun k => P k + V x.1 k + M x.1 :=
        rs_congr fun y hy => fI_eq ws O (hV.arc x hx y hy) t'
      rw [c2, rs_add σ.l (fun k => P k + V x.1 k) fun _ => M x.1, rs_add σ.l P (V x.1), sσ]
    rw [c1, rs_mul, rs_add ρ.l (fun j => rs σ.l P + rs σ.l (V j)) fun j => σ.D * M j, rs_add ρ.l (fun _ => rs σ.l P) fun j => rs σ.l (V j), sρ]
    have c3 : rs ρ.l (fun j => (σ.D : ℝ) * M j) = rs ρ.l M * σ.D := by
      rw [← rs_mul]
      exact rs_congr fun x _ => mul_comm _ _
    rw [c3, ← f₃, ← g₁, ← g₂]
    have dρ' := dρ.ne'
    have dσ' := dσ.ne'
    field_simp
    ring
  rw [S04.testVal, ctl_ctR]
  simp only [ctR]
  have h0 := core t
  have h1 := core (t - 1)
  have h2 := core (t + 1)
  rw [show t + (s : ℤ) - 1 = t - 1 + (s : ℤ) by ring, show t + (s : ℤ) + 1 = t + 1 + (s : ℤ) by ring]
  linear_combination (8 * h0 - h1 - h2) / 6

/- ### The rows of a panel -/

theorem toRow_ctl {i : ℕ} (hi : 1 ≤ i) : toRow (ctlN i) = S04.Row.ctl (i : ℤ) := by
  show (⟨6, [(((i - 1 : ℕ) : ℤ), -((1 : ℕ) : ℤ)), ((i : ℤ), ((8 : ℕ) : ℤ)), (((i + 1 : ℕ) : ℤ), -((1 : ℕ) : ℤ))]⟩ : S04.Row) = _
  rw [S04.Row.ctl, Nat.cast_sub hi]
  push_cast
  rfl

theorem spE_spec : ∀ (l : List RowN) (k : ℕ), (spE l k).map (fun E : RowE => E.r) = l ∧ ∀ E ∈ spE l k, E.ct = 0 := by
  intro l
  induction l with
  | nil => exact fun k => ⟨rfl, fun E hE => absurd hE List.not_mem_nil⟩
  | cons r l ih =>
    intro k
    obtain ⟨h1, h2⟩ := ih (Nat.succ k)
    refine ⟨?_, fun E hE => ?_⟩
    · show r :: (spE l (Nat.succ k)).map (fun E : RowE => E.r) = r :: l
      rw [h1]
    · rcases List.mem_cons.1 (show E ∈ RowE.mk k 0 r :: spE l (Nat.succ k) from hE) with rfl | hm
      · rfl
      · exact h2 E hm

theorem rows_eq (d : Dn) : d.rows = spE d.sp 0 ++ (List.range d.ma).map fun i : ℕ => RowE.mk (S03.lenL d.sp + i) (d.ja + i) (ctlN (d.ja + i)) := by
  rw [Dn.rows, appL_eq, mapL_eq, iota_eq, List.range_eq_range']
  rfl

theorem rows_map (d : Dn) : d.rows.map (fun E : RowE => toRow E.r) = d.sp.map toRow ++ (List.range d.ma).map fun i : ℕ => toRow (ctlN (d.ja + i)) := by
  rw [rows_eq, List.map_append, List.map_map]
  congr 1
  exact (List.map_map (f := fun E : RowE => E.r) (g := toRow) (l := spE d.sp 0)).symm.trans (congrArg (List.map toRow) (spE_spec d.sp 0).1)

theorem rows_ct (d : Dn) : ∀ E ∈ d.rows, 1 ≤ E.ct → E.r = ctlN E.ct := by
  intro E hE h1
  rw [rows_eq] at hE
  rcases List.mem_append.1 hE with h | h
  · rw [(spE_spec d.sp 0).2 E h] at h1
    exact absurd h1 (by norm_num)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    rfl

/-- The rows of one direction are S04's. -/
theorem dn_rows (kind j₀ j₁ : ℕ) {T : List RowN} {T' : List S04.Row} (hT : T.map toRow = T') : (dnOf kind j₀ j₁ T).rows.map (fun E : RowE => toRow E.r) =
    if kind = 0 then S04.rowsR j₀ j₁ else if kind = 1 then T' else [.raw (j₀ : ℤ)] := by
  rw [rows_map]
  match kind with
  | 0 =>
    rw [if_pos rfl, S04.rowsR]
    match j₀ with
    | 0 =>
      show [toRow (rawN 0), toRow clampN] ++ (List.range (j₁ + 3 - 1)).map (fun i : ℕ => toRow (ctlN (1 + i))) = _
      rw [if_pos rfl]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
    | 1 =>
      show [toRow clampN] ++ (List.range (j₁ + 3 - 1)).map (fun i : ℕ => toRow (ctlN (1 + i))) = _
      rw [if_neg one_ne_zero, if_pos rfl]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
    | j + 2 =>
      show [] ++ (List.range (j₁ + 3 - (j + 1))).map (fun i : ℕ => toRow (ctlN (j + 1 + i))) = _
      rw [if_neg (by omega), if_neg (by omega), show max 1 (j + 2 - 1) = j + 1 by omega]
      congr 1
      exact List.map_congr_left fun i _ => toRow_ctl (by omega)
  | 1 =>
    rw [if_neg one_ne_zero, if_pos rfl, ← hT]
    show T.map toRow ++ [] = _
    rw [List.append_nil]
  | k + 2 =>
    rw [if_neg (by omega), if_neg (by omega)]
    rfl

theorem rowsT2_eq : rowsT2N.map toRow = S04.rowsT2 := rfl
theorem rowsT3_eq : rowsT3N.map toRow = S04.rowsT3 := rfl

/- ### Lists term by term -/

theorem all2_left {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ a ∈ l, ∃ b ∈ r, f a b = true := by
  intro l
  induction l with
  | nil => exact fun _ a ha => absurd ha List.not_mem_nil
  | cons x l ih =>
    intro r h a ha
    cases r with
    | nil => exact absurd h Bool.false_ne_true
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      rcases List.mem_cons.1 ha with rfl | hm
      · exact ⟨y, List.mem_cons_self, h1⟩
      · obtain ⟨b, hb, k⟩ := ih h2 a hm
        exact ⟨b, List.mem_cons_of_mem _ hb, k⟩

theorem all2_right {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ b ∈ r, ∃ a ∈ l, f a b = true := by
  intro l
  induction l with
  | nil =>
    intro r h b hb
    cases r with
    | nil => exact absurd hb List.not_mem_nil
    | cons y r => exact absurd h Bool.false_ne_true
  | cons x l ih =>
    intro r h b hb
    cases r with
    | nil => exact absurd hb List.not_mem_nil
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      rcases List.mem_cons.1 hb with rfl | hm
      · exact ⟨x, List.mem_cons_self, h1⟩
      · obtain ⟨a, ha, k⟩ := ih h2 b hm
        exact ⟨a, List.mem_cons_of_mem _ ha, k⟩

theorem all2_nth {α β : Type} {f : α → β → Bool} (d : α) (d' : β) : ∀ {l : List α} {r : List β}, S02.Lev.all2 f l r = true → ∀ i < r.length, f (l.getD i d) (r.getD i d') = true := by
  intro l
  induction l with
  | nil =>
    intro r h i hi
    cases r with
    | nil => exact absurd hi (Nat.not_lt_zero i)
    | cons y r => exact absurd h Bool.false_ne_true
  | cons x l ih =>
    intro r h i hi
    cases r with
    | nil => exact absurd hi (Nat.not_lt_zero i)
    | cons y r =>
      obtain ⟨h1, h2⟩ := andB_iff.1 (show andB (f x y) (S02.Lev.all2 f l r) = true from h)
      cases i with
      | zero => exact h1
      | succ i => exact ih h2 i (Nat.lt_of_succ_lt_succ hi)

theorem mem_pairs {X Y : List RowE} {ρ σ : RowE} (h1 : ρ ∈ X) (h2 : σ ∈ Y) : (ρ, σ) ∈ pairsE X Y := by
  rw [pairsE, flat_eq, mapL_eq]
  refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨ρ, h1, rfl⟩, ?_⟩
  rw [mapL_eq]
  exact List.mem_map.2 ⟨σ, h2, rfl⟩

/-- One test of a panel. -/
theorem lnkT_ok (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {n st al : ℕ} (hn : 0 < n) (hst : n * st = 12582912) {L : Lvl} (hS : lnkS st al L = true) {oP oM : ℕ} {d : Nd}
    {ρ σ : RowE} (hρ : 1 ≤ ρ.ct → ρ.r = ctlN ρ.ct) (hσ : 1 ≤ σ.ct → σ.r = ctlN σ.ct) (h : lnkT st al L oP oM d (ρ, σ) = true) :
    d.x = oP + σ.i ∧ d.y = oM + ρ.i ∧ ∃ w : ℕ, VOK ws O R n L.sd al L.g L.Dc d.s w (L.rV.getD d.v []) ρ.r σ.r := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  refine ⟨Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, ?_⟩
  rw [nthL_eq, nthL_eq] at h2
  rcases hc : L.cV.getD d.v 0 with _ | c
  · rw [hc] at h2
    exact ⟨_, lnkV_ok ws O R hn hst h2⟩
  · rw [hc] at h2
    obtain ⟨h5, h6⟩ := andB_iff.1 h2
    obtain ⟨a1, h7⟩ := andB_iff.1 h5
    obtain ⟨a2, a3⟩ := andB_iff.1 h7
    obtain ⟨a4, a5⟩ := andB_iff.1 h6
    have b1 : 1 ≤ ρ.ct := Nat.le_of_ble_eq_true a1
    have b2 : 1 ≤ σ.ct := Nat.le_of_ble_eq_true a2
    have b3 : L.ks ≤ σ.ct := Nat.le_of_ble_eq_true a3
    have b4 : ρ.ct + σ.ct = c + 1 + L.ks := Nat.eq_of_beq_eq_true a4
    have b5 : d.s * st = 2 * L.g * (σ.ct - L.ks) := Nat.eq_of_beq_eq_true a5
    have hlt : d.v < L.cV.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (not_lt.1 hge)] at hc
      exact absurd hc (Nat.succ_ne_zero c).symm
    have k := all2_nth [] 0 hS d.v hlt
    rw [hc] at k
    obtain ⟨k1, k2⟩ := andB_iff.1 k
    have b6 : 1 ≤ L.ks := Nat.le_of_ble_eq_true k1
    rw [hρ b1, hσ b2]
    exact ⟨_, shared ws O R hn hst (lnkV_ok ws O R hn hst k2) (Nat.succ_pos c) b6 b1 b3 b4 b5⟩

end Lnk

/-- **The links.** -/
theorem linkStmt : LinkStmt := by
  intro ws N n st ps L hn hst hl H p hp hpn
  obtain ⟨h1, h2⟩ := andB_iff.1 hl
  obtain ⟨hS, hA⟩ := andB_iff.1 h2
  have hDc : 1 ≤ L.Dc := Nat.le_of_ble_eq_true h1
  have hDc' : (0 : ℝ) < L.Dc := by exact_mod_cast hDc
  obtain ⟨e, he, hP⟩ := Lnk.all2_left hA p hp
  obtain ⟨q1, q2⟩ := andB_iff.1 hP
  obtain ⟨q3, q4⟩ := andB_iff.1 q1
  obtain ⟨q5, q6⟩ := andB_iff.1 q4
  have ea : L.a = p.a := Nat.eq_of_beq_eq_true q3
  have eg : L.g = p.g := Nat.eq_of_beq_eq_true q5
  have em : L.m = p.m := Nat.eq_of_beq_eq_true q6
  obtain ⟨rY, q7⟩ := andB_iff.1 q2
  obtain ⟨rX, rT⟩ := andB_iff.1 q7
  have eX : (dnOf p.kind p.j₀ p.j₁ rowsT2N).rows.map (fun E : RowE => Lnk.toRow E.r) = p.rx := Lnk.dn_rows _ _ _ Lnk.rowsT2_eq
  have eY : (dnOf p.kind p.k₀ p.k₁ rowsT3N).rows.map (fun E : RowE => Lnk.toRow E.r) = p.ry := Lnk.dn_rows _ _ _ Lnk.rowsT3_eq
  refine ⟨0, fun x y hx hy q hq t => ?_⟩
  obtain ⟨ρ', hρ', hq'⟩ := List.mem_flatMap.1 hq
  obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hq'
  rw [← eX] at hρ'
  rw [← eY] at hσ'
  obtain ⟨ρ, mρ, rfl⟩ := List.mem_map.1 hρ'
  obtain ⟨σ, mσ, rfl⟩ := List.mem_map.1 hσ'
  obtain ⟨d, hd, hT⟩ := Lnk.all2_right rT (ρ, σ) (Lnk.mem_pairs mρ mσ)
  obtain ⟨dx, dy, w, hV⟩ := Lnk.lnkT_ok ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst hS (Lnk.rows_ct _ ρ mρ) (Lnk.rows_ct _ σ mσ) hT
  have kY := allL_mem _ _ rY σ mσ
  have kX := allL_mem _ _ rX ρ mρ
  obtain ⟨y1, y2⟩ := andB_iff.1 kY
  obtain ⟨y3, y4⟩ := andB_iff.1 y1
  obtain ⟨x1, x2⟩ := andB_iff.1 kX
  obtain ⟨x3, x4⟩ := andB_iff.1 x1
  have hrP := Lnk.lnk1_sum ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst L.sd y2
  have hrM := Lnk.lnk1_sum ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) hn hst L.sd x2
  rw [nthL_eq] at hrP hrM
  have key := Lnk.star ws (S04.gridN N x y) (a := L.a) x3 y3 (Nat.eq_of_beq_eq_true y4) (Nat.eq_of_beq_eq_true x4) hrP hrM hV t
  have hH := H e he d hd x y hx hy t
  have hN : nodeR ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) n L d t =
      (L.Dc : ℝ) * S04.testVal ws (S04.gridN N x y) (π / 6 + ang L.a) 0 n L.g (Lnk.toRow ρ.r) (Lnk.toRow σ.r) t := by
    rw [key, nodeR, dx, dy]
    show recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ t + recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ t +
      recR (fun i => ctR (Lnk.sdf ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) L.sd n i)) _ (t + d.s) = _
    rw [Lnk.recR_ct, Lnk.recR_ct, Lnk.recR_ct]
    rfl
  rw [hN, show -((L.Dc : ℝ) * L.m / 2 ^ 60) = (L.Dc : ℝ) * -((L.m : ℝ) / 2 ^ 60) by ring] at hH
  have fin := le_of_mul_le_mul_left hH hDc'
  rw [← ea, ← eg, ← em, hpn]
  exact fin

end

end E99Hoop.Slim.S18
