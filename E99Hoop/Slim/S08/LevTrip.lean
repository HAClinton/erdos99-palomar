module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S03.PackW

@[expose] public section

/-!
# Three tables make a test

`tripStmt : TripStmt`. A lane of `P.F = 2(m+1)` bits holds two halves below `2^(m+1)`; the sum of three tables, the constant and no carries (`core`): the test says that both
halves of a lane `r < n` are below `2^m`. The constant is `2^m + 2 - q` with `q = ⌊(θ + 3K - tt·ac)/2^m2⌋`; so `f₁ + f₂ + f₃ + 3 ≤ q` (`last`), cut off at 0 or not.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

namespace Trip

/- ### Bits of a lane -/

theorem bit_top {m x : ℕ} (hx : x < 2 ^ (m + 1)) : x.testBit m = decide (2 ^ m ≤ x) := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [pow_succ] at hx
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : 2 ^ m ≤ x
  · have e : x / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e]
    simp [h]
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [h]

theorem bit_lo {m a b : ℕ} (ha : a < 2 ^ (m + 1)) : (a + 2 ^ (m + 1) * b).testBit m = decide (2 ^ m ≤ a) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add b ha, if_pos (Nat.lt_succ_self m), bit_top ha]

theorem bit_hi {m a b : ℕ} (ha : a < 2 ^ (m + 1)) (hb : b < 2 ^ (m + 1)) : (a + 2 ^ (m + 1) * b).testBit (m + 1 + m) = decide (2 ^ m ≤ b) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add b ha, if_neg (by omega), Nat.add_sub_cancel_left, bit_top hb]

/-- Two halves fit in a lane. -/
theorem lane {p a b : ℤ} (a0 : 0 ≤ a) (a1 : a < p) (b0 : 0 ≤ b) (b1 : b < p) : 0 ≤ a + p * b ∧ a + p * b < p * p := by
  have h1 : 0 ≤ p * b := mul_nonneg (by linarith) b0
  have h2 : p * b ≤ p * (p - 1) := mul_le_mul_of_nonneg_left (by omega) (by linarith)
  constructor
  · linarith
  · linarith [mul_sub p p 1, mul_one p]

/- ### The sum of the tables, lane by lane -/

theorem core {w m B n R M C s τ₁ τ₂ τ₃ : ℕ} {f₁ g₁ f₂ g₂ f₃ g₃ : ℕ → ℤ} (hw : w = 2 * (m + 1)) (hB : 2 ^ m = 4 * B) (hR : 0 < R) (hnR : n ≤ R) (hC : C ≤ 2 ^ m + 2)
    (p₁ : IsPack w (M * R) τ₁ (fun D => f₁ D + 2 ^ (m + 1) * g₁ D)) (b₁ : ∀ D < M * R, 0 ≤ f₁ D ∧ f₁ D < B ∧ 0 ≤ g₁ D ∧ g₁ D < B)
    (p₂ : IsPack w (M * R) τ₂ (fun D => f₂ D + 2 ^ (m + 1) * g₂ D)) (b₂ : ∀ D < M * R, 0 ≤ f₂ D ∧ f₂ D < B ∧ 0 ≤ g₂ D ∧ g₂ D < B)
    (p₃ : IsPack w (M * R) τ₃ (fun D => f₃ D + 2 ^ (m + 1) * g₃ D)) (b₃ : ∀ D < M * R, 0 ≤ f₃ D ∧ f₃ D < B ∧ 0 ≤ g₃ D ∧ g₃ D < B)
    (ht : (τ₁ + C * (2 ^ (m + 1) + 1) * rep w (M * R) + τ₂ + τ₃ >>> (w * s)) &&&
      (((2 ^ (w * n) - 1) * rep (w * R) M) &&& (2 ^ m * (2 ^ (m + 1) + 1) * rep w (M * R))) = 0)
    {D : ℕ} (hD : D + s < M * R) (hr : D % R < n) :
    f₁ D + f₂ D + f₃ (D + s) + C < 2 ^ m ∧ g₁ D + g₂ D + g₃ (D + s) + C < 2 ^ m := by
  have hw0 : 0 < w := by omega
  have hBz : (2 : ℤ) ^ m = 4 * B := by exact_mod_cast hB
  have hHz : (2 : ℤ) ^ (m + 1) = 8 * B := by rw [pow_succ, hBz]; ring
  have hWz : (2 : ℤ) ^ w = 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [hw, two_mul, pow_add]
  have hCz : (C : ℤ) ≤ 4 * B + 2 := by rw [hB] at hC; exact_mod_cast hC
  have small : ∀ a b : ℤ, 0 ≤ a → a < B → 0 ≤ b → b < B → 0 ≤ a + 2 ^ (m + 1) * b ∧ a + 2 ^ (m + 1) * b < 2 ^ w := fun a b a0 a1 b0 b1 => by
    rw [hWz]
    exact lane a0 (by rw [hHz]; linarith) b0 (by rw [hHz]; linarith)
  have q₃ := p₃.dropz (fun i hi => (small _ _ (b₃ i hi).1 (b₃ i hi).2.1 (b₃ i hi).2.2.1 (b₃ i hi).2.2.2).1)
    (fun i hi => (small _ _ (b₃ i hi).1 (b₃ i hi).2.1 (b₃ i hi).2.2.1 (b₃ i hi).2.2.2).2) s
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℤ, F = fun i => f₁ i + f₂ i + (if s + i < M * R then f₃ (s + i) else 0) + C := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℤ, G = fun i => g₁ i + g₂ i + (if s + i < M * R then g₃ (s + i) else 0) + C := ⟨_, rfl⟩
  have p := (((p₁.add (const_pack hw0 (M * R) (C * (2 ^ (m + 1) + 1)))).add p₂).add q₃).congr (g := fun i => F i + 2 ^ (m + 1) * G i) fun i _ => by
    rw [hF, hG]
    push_cast
    split_ifs <;> ring
  have bd : ∀ i < M * R, (0 ≤ F i ∧ F i < 2 ^ (m + 1)) ∧ 0 ≤ G i ∧ G i < 2 ^ (m + 1) := fun i hi => by
    have h1 := b₁ i hi
    have h2 := b₂ i hi
    have h3 := b₃ (s + i)
    rw [hF, hG, hHz]
    beta_reduce
    split_ifs with hc
    · have h3 := h3 hc
      omega
    · omega
  have m1 := PackW.lowm_pack (K := M) hw0 hR hnR
  have m2 := const_pack hw0 (M * R) (2 ^ m * (2 ^ (m + 1) + 1))
  have hD0 : D < M * R := by omega
  obtain ⟨⟨F0, F1⟩, G0, G1⟩ := bd D hD0
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le F0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le G0
  have ha1 : a < 2 ^ (m + 1) := by rw [ha] at F1; exact_mod_cast F1
  have hb1 : b < 2 ^ (m + 1) := by rw [hb] at G1; exact_mod_cast G1
  have hd : (F D + 2 ^ (m + 1) * G D).toNat = a + 2 ^ (m + 1) * b := by
    rw [ha, hb, show (a : ℤ) + 2 ^ (m + 1) * (b : ℤ) = ((a + 2 ^ (m + 1) * b : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hcm : 2 ^ m * (2 ^ (m + 1) + 1) = 2 ^ m + 2 ^ (m + 1) * 2 ^ m := by ring
  have hmm : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  have tst : ∀ t < w, (2 ^ m * (2 ^ (m + 1) + 1)).testBit t = true → (a + 2 ^ (m + 1) * b).testBit t = false := fun t htw hc => by
    obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := w) (D := w * D + t) (q := D) (j := t) htw rfl
    have e := congrArg (fun z : ℕ => z.testBit (w * D + t)) ht
    simp only [Nat.testBit_and, Nat.zero_testBit] at e
    rw [p.testBit hw0 (fun i hi => (lane (bd i hi).1.1 (bd i hi).1.2 (bd i hi).2.1 (bd i hi).2.2).1)
        (fun i hi => by rw [hWz]; exact (lane (bd i hi).1.1 (bd i hi).1.2 (bd i hi).2.1 (bd i hi).2.2).2),
      m1.testBit hw0 (fun i _ => by split_ifs <;> [linarith [one_le_pow₀ (M₀ := ℤ) (a := 2) (n := w) (by norm_num)]; exact le_rfl])
        (fun i _ => by split_ifs <;> [linarith; positivity]),
      m2.testBit hw0 (fun i _ => Int.natCast_nonneg _) (fun i _ => by
        have h1 : (0 : ℤ) < 2 ^ m := by positivity
        rw [hWz]
        push_cast
        rw [pow_succ]
        nlinarith), e1, e2] at e
    rw [if_pos hr, hd, PackW.toNat_ones, Int.toNat_natCast, hc, Nat.testBit_two_pow_sub_one, decide_eq_true hD0, decide_eq_true htw] at e
    simpa using e
  have t1 := tst m (by omega) (by rw [hcm, bit_lo hmm]; simp)
  have t2 := tst (m + 1 + m) (by omega) (by rw [hcm, bit_hi hmm hmm]; simp)
  rw [bit_lo ha1, decide_eq_false_iff_not, not_le] at t1
  rw [bit_hi ha1 hb1, decide_eq_false_iff_not, not_le] at t2
  have r1 : F D < 2 ^ m := by rw [ha]; exact_mod_cast t1
  have r2 : G D < 2 ^ m := by rw [hb]; exact_mod_cast t2
  rw [hF] at r1
  rw [hG] at r2
  beta_reduce at r1 r2
  rw [if_pos (by omega), Nat.add_comm s D] at r1 r2
  exact ⟨r1, r2⟩

/- ### The place of a lane -/

/-- The lane of the position `(x, y)` and the turn `r`. -/
def pl (H R x y r : ℕ) : ℕ := x * (2 * H * R) + (y * R + r)

theorem pl_spec {H R x y r : ℕ} (hx : x < H) (hy : y < 2 * H) (hr : r < R) :
    pl H R x y r < 2 * H * H * R ∧ pl H R x y r / (2 * H * R) = x ∧ pl H R x y r / R % (2 * H) = y ∧ pl H R x y r % R = r := by
  have h1 : y * R + r < 2 * H * R := by
    calc y * R + r < (y + 1) * R := by rw [Nat.succ_mul]; omega
      _ ≤ 2 * H * R := Nat.mul_le_mul_right R hy
  obtain ⟨a1, -⟩ := PackW.divmod_unique (n := 2 * H * R) (D := pl H R x y r) (q := x) (j := y * R + r) h1 (by unfold pl; ring)
  obtain ⟨a2, a3⟩ := PackW.divmod_unique (n := R) (D := pl H R x y r) (q := 2 * H * x + y) (j := r) hr (by unfold pl; ring)
  refine ⟨?_, a1, ?_, a3⟩
  · have h2 : (x + 1) * (2 * H * R) = x * (2 * H * R) + 2 * H * R := Nat.succ_mul _ _
    calc pl H R x y r < (x + 1) * (2 * H * R) := by unfold pl; omega
      _ ≤ H * (2 * H * R) := Nat.mul_le_mul_right _ hx
      _ = 2 * H * H * R := by ring
  · rw [a2, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

/-- A table with its lanes in one row. -/
theorem flat {P : Par} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} {a τ m B : ℕ} (hm : P.F / 2 = m + 1) (hB : 2 ^ (m + 1 - 3) = B)
    (hR : 0 < P.n + l.ext) (hH : 0 < l.H) (h : TabHolds P l groups z a τ) :
    ∃ f g : ℕ → ℤ, IsPack P.F (2 * l.H * l.H * (P.n + l.ext)) τ (fun D => f D + 2 ^ (m + 1) * g D) ∧
      (∀ D < 2 * l.H * l.H * (P.n + l.ext), 0 ≤ f D ∧ f D < B ∧ 0 ≤ g D ∧ g D < B) ∧
      ∀ x < l.H, ∀ y < 2 * l.H, ∀ r < P.n + l.ext,
        Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + (m + 1) - 5) < 2 ^ l.m2 * (f (pl l.H (P.n + l.ext) x y r) + 1) ∧
        Vz l groups z (x + l.H) y (r % P.n) + l.tt * a + 2 ^ (l.m2 + (m + 1) - 5) < 2 ^ l.m2 * (g (pl l.H (P.n + l.ext) x y r) + 1) := by
  obtain ⟨f, g, hp, hb⟩ := h
  rw [hm] at hp hb
  have hBz : (2 : ℤ) ^ (m + 1 - 3) = B := by exact_mod_cast hB
  refine ⟨fun D => f (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)),
    fun D => g (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)), ?_, fun D hD => ?_, fun x hx y hy r hr => ?_⟩
  · rw [show 2 * l.H * l.H * (P.n + l.ext) = l.H * (2 * l.H * (P.n + l.ext)) by ring]
    exact hp
  · have hx : D / (2 * l.H * (P.n + l.ext)) < l.H := Nat.div_lt_of_lt_mul (by rw [show 2 * l.H * (P.n + l.ext) * l.H = 2 * l.H * l.H * (P.n + l.ext) by ring]; exact hD)
    obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := hb _ hx _ (Nat.mod_lt (D / (P.n + l.ext)) (show 0 < 2 * l.H by omega)) _ (Nat.mod_lt D hR)
    rw [hBz] at c2 c4
    exact ⟨c1, c2, c3, c4⟩
  · obtain ⟨-, e1, e2, e3⟩ := pl_spec hx hy hr
    beta_reduce
    rw [e1, e2, e3]
    exact (hb x hx y hy r hr).2

/- ### The numbers of `conB` -/

theorem shZ_eq (P : Par) (l : LP) (θ ac x s : ℕ) : shZ (cB P l θ ac) x s = x >>> (P.F * s) := by
  cases s with
  | zero => rfl
  | succ s => rfl

theorem cst_eq (P : Par) (l : LP) (θ ac : ℕ) : (cB P l θ ac).cst =
    (2 ^ (P.F / 2 - 1) + 2 - (θ + 3 * 2 ^ (l.m2 + P.F / 2 - 5) - l.tt * ac) / 2 ^ l.m2) * (2 ^ (P.F / 2) + 1) * rep P.F (2 * l.H * l.H * (P.n + l.ext)) :=
  congrArg (fun z : ℕ => (2 ^ (P.F / 2 - 1) + 2 - (θ + 3 * 2 ^ (l.m2 + P.F / 2 - 5) - l.tt * ac) / 2 ^ l.m2) * (2 ^ (P.F / 2) + 1) * z) (repS_eq P.F _)

theorem tp2_eq (P : Par) (l : LP) (θ ac : ℕ) : (cB P l θ ac).tp2 =
    ((2 ^ (P.F * P.n) - 1) * rep (P.F * (P.n + l.ext)) (2 * l.H * l.H)) &&& (2 ^ (P.F / 2 - 1) * (2 ^ (P.F / 2) + 1) * rep P.F (2 * l.H * l.H * (P.n + l.ext))) := by
  show (repS (P.F * (P.n + l.ext)) (2 * l.H * l.H) <<< (P.F * P.n) - repS (P.F * (P.n + l.ext)) (2 * l.H * l.H)) &&&
    (2 ^ (P.F / 2 - 1) * (2 ^ (P.F / 2) + 1) * repS P.F (2 * l.H * l.H * (P.n + l.ext))) = _
  rw [repS_eq, repS_eq, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (rep (P.F * (P.n + l.ext)) (2 * l.H * l.H)) (2 ^ (P.F * P.n))]

/- ### The end -/

theorem last {Q θ K t p : ℕ} {f₁ f₂ f₃ v₁ v₂ v₃ : ℤ} (hQ : 0 < Q) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃)
    (h : f₁ + f₂ + f₃ + ((p + 2 - (θ + 3 * K - t) / Q : ℕ) : ℤ) < p) (e₁ : v₁ + K < Q * (f₁ + 1)) (e₂ : v₂ + K < Q * (f₂ + 1)) (e₃ : v₃ + K < Q * (f₃ + 1)) :
    v₁ + v₂ + v₃ + t ≤ θ := by
  have hq := Nat.mul_div_le (θ + 3 * K - t) Q
  generalize (θ + 3 * K - t) / Q = q at h hq
  have h3 : f₁ + f₂ + f₃ + 3 ≤ q := by omega
  have h4 : (Q : ℤ) * (f₁ + f₂ + f₃ + 3) ≤ Q * q := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg Q)
  have h5 : 0 < Q * q := Nat.mul_pos hQ (by omega)
  have h6 : Q * q + t ≤ θ + 3 * K := by omega
  have h7 : (Q : ℤ) * q + t ≤ θ + 3 * K := by exact_mod_cast h6
  linarith

end Trip

open Trip

/-- **Three tables make a test.** -/
theorem tripStmt : TripStmt := by
  unfold TripStmt
  intro P groups l z₁ z₂ z₃ a₁ a₂ a₃ τ₁ τ₂ τ₃ s θ ac hG hT hB T₁ T₂ T₃ hs h x y j hx hy hj
  obtain ⟨k, hk⟩ := hB.F_even
  have hF := hB.F_lo
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : P.F / 2 = m + 1 := by omega
  obtain ⟨B, hBm⟩ : ∃ B, 2 ^ (m + 1 - 3) = B := ⟨_, rfl⟩
  have hB4 : 2 ^ m = 4 * B := by
    rw [← hBm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hR : 0 < P.n + l.ext := by have := hG.n_pos; omega
  obtain ⟨f₁, g₁, p₁, b₁, v₁⟩ := flat hm hBm hR hT.H_pos T₁
  obtain ⟨f₂, g₂, p₂, b₂, v₂⟩ := flat hm hBm hR hT.H_pos T₂
  obtain ⟨f₃, g₃, p₃, b₃, v₃⟩ := flat hm hBm hR hT.H_pos T₃
  have ht : (τ₁ + (cB P l θ ac).cst + τ₂ + shZ (cB P l θ ac) τ₃ s) &&& (cB P l θ ac).tp2 = 0 := Nat.eq_of_beq_eq_true h
  rw [cst_eq, tp2_eq, shZ_eq, hm, Nat.add_sub_cancel] at ht
  -- the position in the lower half
  have main : ∀ x < l.H, (Vz l groups z₁ x y j + Vz l groups z₂ x y j + Vz l groups z₃ x y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ) ∧
      Vz l groups z₁ (x + l.H) y j + Vz l groups z₂ (x + l.H) y j + Vz l groups z₃ (x + l.H) y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ := by
    intro x hx
    have hj1 : j < P.n + l.ext := by omega
    have hj2 : j + s < P.n + l.ext := by omega
    obtain ⟨d1, -, -, d2⟩ := pl_spec hx hy hj1
    obtain ⟨d3, -⟩ := pl_spec hx hy hj2
    have e : pl l.H (P.n + l.ext) x y (j + s) = pl l.H (P.n + l.ext) x y j + s := by unfold pl; omega
    have w₁ := v₁ x hx y hy j hj1
    have w₂ := v₂ x hx y hy j hj1
    have w₃ := v₃ x hx y hy (j + s) hj2
    have c₁ := b₁ _ d1
    have c₂ := b₂ _ d1
    have c₃ := b₃ _ d3
    rw [Nat.mod_eq_of_lt hj] at w₁ w₂
    rw [e] at w₃ c₃ d3
    obtain ⟨r1, r2⟩ := core (n := P.n) hk hB4 hR (Nat.le_add_right _ _) (Nat.sub_le _ _) p₁ b₁ p₂ b₂ p₃ b₃ ht d3 (by rw [d2]; exact hj)
    have k1 := last (Q := 2 ^ l.m2) (K := 2 ^ (l.m2 + (m + 1) - 5)) (p := 2 ^ m) (Nat.two_pow_pos _) c₁.1 c₂.1 c₃.1 (by push_cast at r1 ⊢; exact r1)
      (by push_cast; exact w₁.1) (by push_cast; exact w₂.1) (by push_cast; exact w₃.1)
    have k2 := last (Q := 2 ^ l.m2) (K := 2 ^ (l.m2 + (m + 1) - 5)) (p := 2 ^ m) (Nat.two_pow_pos _) c₁.2.2.1 c₂.2.2.1 c₃.2.2.1 (by push_cast at r2 ⊢; exact r2)
      (by push_cast; exact w₁.2) (by push_cast; exact w₂.2) (by push_cast; exact w₃.2)
    push_cast at k1 k2 ⊢
    exact ⟨by linarith, by linarith⟩
  by_cases hc : x < l.H
  · exact (main x hc).1
  · have := (main (x - l.H) (by omega)).2
    rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hc)] at this

end E99Hoop.Slim.S02.Lev
