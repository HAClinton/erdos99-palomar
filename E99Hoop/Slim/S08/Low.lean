module

public import E99Hoop.Slim.S08.Check
public import E99Hoop.Wall.CertForms
public import E99Hoop.Wall.Measurable
public import E99Hoop.Wall.Packing
public import E99Hoop.Interfaces.WEven

@[expose] public section

/-!
# From certified cells to `w ≤ √3 (1/4 - p/q)` at almost every tilt

`run p q b C a`: the cells `C` cover the slopes from `a / R` to `b / R`, and each passes with a value that is large enough. `Low p q a b` is what it gives;
the upper end is left out, so that a run of no cells gives nothing and two runs can be joined.
-/

open Real MeasureTheory

namespace E99Hoop.Slim.S08

open Nat (add sub mul div pow ble)

noncomputable section

/-- The soundness of the checker (S07). -/
def Sound : Prop := ∀ (c : Cell) (V : ℕ), cellOK c = true → V * (c.M / 2) ≤ val0 c.W → V * (c.M / 2) ≤ val1 c.W → Cert.CellCost K R c.r0 c.r1 V

/-- The smaller of the two values of a cell (`a - (a - b) = min a b`). -/
def val (c : Cell) : ℕ := div (sub (val0 c.W) (sub (val0 c.W) (val1 c.W))) (div c.M 2)

/-- The cell passes, and its value gives a cost of at most `√3 (1/4 - p/q)` at every slope of the cell. -/
def lowOK (p q : ℕ) (c : Cell) : Bool :=
  cellOK c && ble (mul (pow (mul p 2097152) 2) (add (pow R 2) (mul 3 (pow c.r1 2)))) (pow (mul (mul R q) (val c)) 2)

/-- The cells, in order, cover the slopes from `a / R` to `b / R`, and each passes. -/
def run (p q b : ℕ) (C : List Cell) : ℕ → Bool :=
  @List.rec Cell (fun _ => ℕ → Bool) (fun a => ble b a) (fun c _ ih a => ble c.r0 a && (lowOK p q c && ih c.r1)) C

/-- What a run gives. -/
def Low (p q a b : ℕ) : Prop := ∀ τ : ℝ, GoodTilt τ → 0 < τ → τ < π / 6 → (a : ℝ) / R ≤ tan τ / √3 → tan τ / √3 < (b : ℝ) / R → w τ ≤ √3 * (1 / 4 - p / q)

theorem Low.trans {p q a b c : ℕ} (h : Low p q a b) (h' : Low p q b c) : Low p q a c := fun τ g t0 t1 e0 e1 =>
  (lt_or_ge (tan τ / √3) ((b : ℝ) / R)).elim (h τ g t0 t1 e0) fun e => h' τ g t0 t1 e e1

theorem cost_le {p q V r : ℕ} {τ : ℝ} (hq : 0 < q) (t0 : 0 < τ) (t1 : τ < π / 6) (e : tan τ / √3 ≤ (r : ℝ) / R)
    (h : (p * 2097152) ^ 2 * (R ^ 2 + 3 * r ^ 2) ≤ (R * q * V) ^ 2) :
    √3 / 4 - √3 / 2 * cos τ * ((V : ℝ) / K) ≤ √3 * (1 / 4 - p / q) := by
  have c0 : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 < sin τ := sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have hR : (R : ℝ) = 196608 := by norm_num [R]
  have h := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h
  rw [hR] at h
  rw [tan_eq_sin_div_cos, div_div, hR, div_le_div_iff₀ (by positivity) (by norm_num)] at e
  have e3 : (196608 : ℝ) ^ 2 ≤ cos τ ^ 2 * (196608 ^ 2 + 3 * r ^ 2) := by
    linear_combination mul_self_le_mul_self (by positivity) e + r ^ 2 * cos τ ^ 2 * mul_self_sqrt (zero_le_three (α := ℝ)) - 196608 ^ 2 * sin_sq_add_cos_sq τ
  have h : p * 2097152 ≤ cos τ * V * q := le_of_sq_le_sq (by
    nlinarith [mul_le_mul_of_nonneg_left e3 (sq_nonneg (p * 2097152 : ℝ)), mul_le_mul_of_nonneg_left h (sq_nonneg (cos τ))]) (by positivity)
  rw [show (K : ℝ) = 1048576 by norm_num [K]]
  linear_combination √3 * (div_le_div_iff₀ (by positivity) (by norm_num)).2 h

theorem low_of_run (hS : Sound) {p q a b : ℕ} {C : List Cell} (hq : 0 < q) (h : run p q b C a = true) : Low p q a b := by
  induction C generalizing a with
  | nil =>
    have h : b ≤ a := Nat.le_of_ble_eq_true h
    exact fun τ _ _ _ e0 e1 => (e0.not_gt (e1.trans_le (by gcongr))).elim
  | cons c t ih =>
    obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
    have h0 : c.r0 ≤ a := Nat.le_of_ble_eq_true h0
    have h3 : val c * (c.M / 2) ≤ val0 c.W - (val0 c.W - val1 c.W) := Nat.div_mul_le_self _ _
    refine Low.trans (b := c.r1) (fun τ g t0 t1 e0 e1 => ?_) (ih h)
    obtain ⟨x, hx, hle⟩ := hS c (val c) h1 (by omega) (by omega) τ g t0 t1 (le_trans (by gcongr) e0) e1.le
    exact (w_le_of_mem wallPacking hx).trans (hle.trans (cost_le hq t0 t1 e1.le (Nat.le_of_ble_eq_true h2)))

theorem ae_w_le_of_low {p q : ℕ} (h : Low p q 0 65536) : ∀ᵐ τ : ℝ, w τ ≤ √3 * (1 / 4 - p / q) := by
  have hp : 0 < π / 6 := by positivity
  have hL : ∀ (τ : ℝ) (k : ℤ), GoodTilt τ → 0 < τ + k * (π / 3) → τ + k * (π / 3) < π / 6 → w τ ≤ √3 * (1 / 4 - p / q) := fun τ k g t0 t1 => by
    rw [← w_add_int τ k]
    have h0 := tan_pos_of_pos_of_lt_pi_div_two t0 (by linarith)
    have h1 := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) t1
    rw [tan_pi_div_six] at h1
    refine h _ (by rwa [GoodTilt, latVec_add_int_mul]) t0 t1 (by rw [Nat.cast_zero, zero_div]; positivity) ?_
    rw [show ((65536 : ℕ) : ℝ) / R = 1 / √3 / √3 by rw [div_div, mul_self_sqrt zero_le_three]; norm_num [R]]
    exact div_lt_div_of_pos_right h1 (by positivity)
  have g : ∀ᵐ τ : ℝ, GoodTilt τ := by simpa using countable_not_goodTilt.ae_notMem volume
  filter_upwards [g, (quasiMeasurePreserving_neg volume).ae g, (Set.countable_range fun n : ℤ => (n : ℝ) * (π / 6)).ae_notMem volume] with τ g1 g2 g3
  have n0 := lt_of_le_of_ne ((le_div_iff₀ hp).1 (Int.floor_le (τ / (π / 6)))) fun e => g3 ⟨_, e⟩
  have n1 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (τ / (π / 6)))
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' ⌊τ / (π / 6)⌋ <;> rw [hk] at n0 n1 <;> push_cast at n0 n1
  · exact hL τ (-k) g1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [← w_neg]
    exact hL (-τ) (k + 1) g2 (by push_cast; linarith) (by push_cast; linarith)

end

end E99Hoop.Slim.S08
