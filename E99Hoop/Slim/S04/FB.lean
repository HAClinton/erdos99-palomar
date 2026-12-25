module

public import E99Hoop.Sound.BoundsBase

@[expose] public section

/-!
# The check behind `StepBounds`, fast in the kernel

`nodeOK` of `E99Hoop/Sound/BoundsEval.lean` runs on `ℤ` through instances and compiled matches. `nodeF` computes the same integers with recursors on
`Int`, `Nat`, `List` and the operations on `ℕ` the kernel runs on big numbers; every intermediate number is evaluated once (`letN`, `letZ`) and handed
on to the rest (each function takes what follows as its last argument). **`nodeF_eq`**: `nodeF` and `nodeOK` are the same function; so every theorem
about `nodeOK` serves.
-/

set_option autoImplicit false

open E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04.FB_

noncomputable section

/- ### Numbers -/

/-- `f x`, but `x` is evaluated first. -/
def letN {β : Type} (x : ℕ) (f : ℕ → β) : β := @Nat.rec (fun _ => (ℕ → β) → β) (fun g => g 0) (fun k _ g => g (Nat.succ k)) x f

theorem letN_eq {β : Type} (x : ℕ) (f : ℕ → β) : letN x f = f x := by cases x <;> rfl

/-- `f x`, but `x` is evaluated first. -/
def letZ {β : Type} (x : ℤ) (f : ℤ → β) : β :=
  @Int.rec (fun _ => (ℤ → β) → β) (fun n g => letN n fun n : ℕ => g (Int.ofNat n)) (fun n g => letN n fun n : ℕ => g (Int.negSucc n)) x f

theorem letZ_eq {β : Type} (x : ℤ) (f : ℤ → β) : letZ x f = f x := by
  cases x with
  | ofNat n => exact letN_eq n fun n : ℕ => f (Int.ofNat n)
  | negSucc n => exact letN_eq n fun n : ℕ => f (Int.negSucc n)

/-- `m - k` -/
def sn (m k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat (Nat.sub m k)) (fun j _ => Int.negSucc j) (Nat.sub k m)

theorem sn_eq (m k : ℕ) : sn m k = Int.subNatNat m k := by
  have h : ∀ j : ℕ, k - m = j → sn m k = Int.subNatNat m k := by
    intro j hj
    have h1 : sn m k = @Nat.rec (fun _ => ℤ) (Int.ofNat (m - k)) (fun j _ => Int.negSucc j) (k - m) := rfl
    rw [h1, Int.subNatNat, hj]
    cases j <;> rfl
  exact h _ rfl

/-- `-k` -/
def nz (k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc j) k

theorem nz_eq (k : ℕ) : nz k = Int.negOfNat k := by cases k <;> rfl

def zadd (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => sn m (Nat.succ n)) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => sn n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a b

theorem zadd_eq (a b : ℤ) : zadd a b = a + b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact sn_eq m (Nat.succ n)
  | negSucc m => cases b with
    | ofNat n => exact sn_eq n (Nat.succ m)
    | negSucc n => rfl

def zneg (a : ℤ) : ℤ := @Int.rec (fun _ => ℤ) (fun n => nz n) (fun n => Int.ofNat (Nat.succ n)) a

theorem zneg_eq (a : ℤ) : zneg a = -a := by
  cases a with
  | ofNat n => exact nz_eq n
  | negSucc n => rfl

def zsub (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => sn m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.negSucc (Nat.add m n)) (fun n => sn n m) b) a b

theorem zsub_eq (a b : ℤ) : zsub a b = a - b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n =>
      refine (sn_eq m n).trans ?_
      rw [Int.subNatNat_eq_coe]
      rfl
    | negSucc n => rfl
  | negSucc m => cases b with
    | ofNat n =>
      have h : zsub (Int.negSucc m) (Int.ofNat n) = Int.negSucc (m + n) := rfl
      rw [h, Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
      push_cast
      ring
    | negSucc n =>
      refine (sn_eq n m).trans ?_
      rw [Int.subNatNat_eq_coe, Int.negSucc_eq, Int.negSucc_eq]
      ring

def zmul (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => nz (Nat.mul m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => nz (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a b

theorem zmul_eq (a b : ℤ) : zmul a b = a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nz_eq _
  | negSucc m => cases b with
    | ofNat n => exact nz_eq _
    | negSucc n => rfl

/-- A multiple by a natural number. -/
def zml (c : ℕ) (b : ℤ) : ℤ := @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.mul c n)) (fun n => nz (Nat.mul c (Nat.succ n))) b

theorem zml_eq (c : ℕ) (b : ℤ) : zml c b = Int.ofNat c * b := by
  cases b with
  | ofNat n => rfl
  | negSucc n => exact nz_eq _

/-- `-k` divided by `2^80`, rounded down. -/
def nsh (k : ℕ) : ℤ := @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc (Nat.shiftRight j 80)) k

theorem nsh_eq (k : ℕ) : nsh k = Int.shiftRight (Int.negOfNat k) 80 := by cases k <;> rfl

/-- The product of two numbers in units of `2^-80`. -/
def zmu (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight (Nat.mul m n) 80)) (fun n => nsh (Nat.mul m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => nsh (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.shiftRight (Nat.mul (Nat.succ m) (Nat.succ n)) 80)) b) a b

theorem zmu_eq (a b : ℤ) : zmu a b = mu a b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nsh_eq _
  | negSucc m => cases b with
    | ofNat n => exact nsh_eq _
    | negSucc n => rfl

def zdiv (a b : ℤ) : ℤ :=
  @Int.rec (fun _ => ℤ → ℤ)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => Int.ofNat (Nat.div m n)) (fun n => nz (Nat.div m (Nat.succ n))) b)
    (fun m b => @Int.rec (fun _ => ℤ) (fun n => @Nat.rec (fun _ => ℤ) (Int.ofNat 0) (fun j _ => Int.negSucc (Nat.div m (Nat.succ j))) n)
      (fun n => Int.ofNat (Nat.succ (Nat.div m (Nat.succ n)))) b) a b

theorem zdiv_eq (a b : ℤ) : zdiv a b = Int.ediv a b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n => exact nz_eq _
  | negSucc m => cases b with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

/-- The quotient of two numbers in units of `2^-80`. -/
def zdv (a b : ℤ) : ℤ := zdiv (zml 1208925819614629174706176 a) b

theorem zdv_eq (a b : ℤ) : zdv a b = dv a b := by
  rw [zdv, zdiv_eq, zml_eq, mul_comm]
  rfl

def zabs (a : ℤ) : ℕ := @Int.rec (fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) a

theorem zabs_eq (a : ℤ) : zabs a = Int.natAbs a := by cases a <;> rfl

/- ### The node -/

theorem mu_zero (Y : ℤ) : mu Y 0 = 0 := by
  have h : Int.mul Y 0 = 0 := Int.mul_zero Y
  rw [mu, h]
  rfl

/-- `m` times two steps of `expN`, from a step where the term is real: every second number of the terms is 0. -/
def expGo (Y : ℤ) (m : ℕ) : ℕ → ℤ → ℤ → ℤ → (ℤ → ℤ → Bool) → Bool :=
  @Nat.rec (fun _ => ℕ → ℤ → ℤ → ℤ → (ℤ → ℤ → Bool) → Bool) (fun _ _ c d K => K c d)
    (fun _ ih k a c d K => letN (Nat.succ k) fun k₁ : ℕ => letZ (zdiv (zmu Y a) (Int.ofNat k₁)) fun b : ℤ => letN (Nat.succ k₁) fun k₂ : ℕ =>
      letZ (zneg (zdiv (zmu Y b) (Int.ofNat k₂))) fun a' : ℤ => letZ (zadd c a) fun c' : ℤ => letZ (zadd d b) fun d' : ℤ => ih k₂ a' c' d' K) m

theorem expGo_succ (Y : ℤ) (m k : ℕ) (a c d : ℤ) (K : ℤ → ℤ → Bool) : expGo Y (m + 1) k a c d K =
    letN (Nat.succ k) fun k₁ : ℕ => letZ (zdiv (zmu Y a) (Int.ofNat k₁)) fun b : ℤ => letN (Nat.succ k₁) fun k₂ : ℕ =>
      letZ (zneg (zdiv (zmu Y b) (Int.ofNat k₂))) fun a' : ℤ => letZ (zadd c a) fun c' : ℤ => letZ (zadd d b) fun d' : ℤ => expGo Y m k₂ a' c' d' K := rfl

theorem expN_succ (Y : ℤ) (k : ℕ) : expN Y (k + 1) =
    (⟨-(Int.ediv (mu Y (expN Y k).1.im) (Int.ofNat (Nat.succ k))), Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k))⟩,
      ⟨(expN Y k).2.re + (expN Y k).1.re, (expN Y k).2.im + (expN Y k).1.im⟩) := rfl

theorem ediv_zero' (b : ℤ) : Int.ediv 0 b = 0 := Int.zero_ediv b

theorem expGo_eq (Y : ℤ) (K : ℤ → ℤ → Bool) (m : ℕ) : ∀ k : ℕ, (expN Y k).1.im = 0 →
    expGo Y m k (expN Y k).1.re (expN Y k).2.re (expN Y k).2.im K = K (expN Y (k + 2 * m)).2.re (expN Y (k + 2 * m)).2.im := by
  induction m with
  | zero => exact fun k _ => rfl
  | succ m ih =>
    intro k hk
    have r1 : (expN Y (k + 1)).1.re = 0 := by
      rw [expN_succ]
      simp only [hk, mu_zero, ediv_zero', neg_zero]
    have i1 : (expN Y (k + 1)).1.im = Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)) := rfl
    have i2 : (expN Y (k + 1 + 1)).1.im = 0 := by
      rw [expN_succ]
      simp only [r1, mu_zero, ediv_zero']
    have r2 : (expN Y (k + 1 + 1)).1.re =
        -(Int.ediv (mu Y (Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)))) (Int.ofNat (Nat.succ (Nat.succ k)))) := rfl
    have c2 : (expN Y (k + 1 + 1)).2.re = (expN Y k).2.re + (expN Y k).1.re := by
      have h : (expN Y (k + 1 + 1)).2.re = (expN Y k).2.re + (expN Y k).1.re + (expN Y (k + 1)).1.re := rfl
      rw [h, r1, add_zero]
    have d2 : (expN Y (k + 1 + 1)).2.im = (expN Y k).2.im + Int.ediv (mu Y (expN Y k).1.re) (Int.ofNat (Nat.succ k)) := by
      have h : (expN Y (k + 1 + 1)).2.im = (expN Y k).2.im + (expN Y k).1.im + (expN Y (k + 1)).1.im := rfl
      rw [h, hk, add_zero, i1]
    have h2 := ih (k + 1 + 1) i2
    rw [r2, c2, d2] at h2
    rw [show k + 2 * (m + 1) = k + 1 + 1 + 2 * m by ring, ← h2, expGo_succ]
    simp only [letN_eq, letZ_eq, zneg_eq, zdiv_eq, zmu_eq, zadd_eq]

/-- `exp(iy)` -/
def expF (Y : ℤ) (K : ℤ → ℤ → Bool) : Bool := expGo Y 20 0 (Int.ofNat 1208925819614629174706176) (Int.ofNat 0) (Int.ofNat 0) K

theorem expF_eq (Y : ℤ) (K : ℤ → ℤ → Bool) : expF Y K = K (expI Y).re (expI Y).im := by
  have h := expGo_eq Y K 20 0 rfl
  rw [show 0 + 2 * 20 = 40 from rfl] at h
  exact h

/-- The product of two complex numbers. -/
def cmF (a b c d : ℤ) (K : ℤ → ℤ → Bool) : Bool :=
  letZ (zsub (zmu a c) (zmu b d)) fun x : ℤ => letZ (zadd (zmu a d) (zmu b c)) fun y : ℤ => K x y

theorem cmF_eq (u v : CI) (K : ℤ → ℤ → Bool) : cmF u.re u.im v.re v.im K = K (CI.mul u v).re (CI.mul u v).im := by
  simp only [cmF, letZ_eq, zsub_eq, zadd_eq, zmu_eq]
  rfl

/-- The powers of a complex number, orders 0 to 4. -/
def powF (a b : ℤ) (K : List CI → Bool) : Bool :=
  cmF a b a b fun a2 b2 : ℤ => cmF a b a2 b2 fun a3 b3 : ℤ => cmF a2 b2 a2 b2 fun a4 b4 : ℤ =>
    K [⟨Int.ofNat 1208925819614629174706176, Int.ofNat 0⟩, ⟨a, b⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩]

theorem powF_eq (u : CI) (K : List CI → Bool) : powF u.re u.im K = K (powL u) := by
  rw [powF, cmF_eq, cmF_eq, cmF_eq]
  rfl

def mkF (T : ℤ) (K : Node → Bool) : Bool :=
  expF (zmul T (Int.ofNat 1152921504606846976)) fun a b : ℤ => cmF a b a b fun a2 b2 : ℤ => cmF a b a2 b2 fun a3 b3 : ℤ =>
    cmF a3 b3 a3 b3 fun a6 b6 : ℤ => cmF a6 b6 a6 b6 fun a12 b12 : ℤ => cmF a6 b6 a12 b12 fun a18 b18 : ℤ =>
      letZ (zmu (Int.ofNat 3797952473636338580790842) (Int.ofNat 697973647384795113131132)) fun ps : ℤ =>
        letZ (zmu (Int.ofNat 3797952473636338580790842) a) fun A : ℤ => letZ (zmu ps b) fun B : ℤ =>
          letZ (zmu (Int.ofNat 3797952473636338580790842) b) fun A' : ℤ => letZ (zmu ps a) fun B' : ℤ =>
            expF (zsub A B) fun u v : ℤ => powF u v fun U : List CI => expF (zml 2 B) fun u v : ℤ => powF u v fun V : List CI =>
              K ⟨A, B, A', B', U, V, ⟨a3, b3⟩, ⟨a6, b6⟩, ⟨a12, b12⟩, ⟨a18, b18⟩⟩

theorem mkF_eq (T : ℤ) (K : Node → Bool) : mkF T K = K (mkNode T) := by
  have h1 : zmul T (Int.ofNat 1152921504606846976) = T * 1152921504606846976 := zmul_eq _ _
  rw [mkF, h1, expF_eq, cmF_eq, cmF_eq, cmF_eq, cmF_eq, cmF_eq]
  simp only [letZ_eq, zmu_eq, zsub_eq, zml_eq, expF_eq, powF_eq]
  rfl

/- ### One wave -/

/-- A line of a table, its numbers side by side. -/
structure FW where
  p : ℤ
  q : ℤ
  c1 : ℤ
  c2 : ℤ
  a1 : ℤ
  a1' : ℤ
  a2 : ℤ
  a2' : ℤ
  a3 : ℤ
  a3' : ℤ
  b1 : ℤ
  b1' : ℤ
  b2 : ℤ
  b2' : ℤ
  b3 : ℤ
  b3' : ℤ

def FW.toWave (r : FW) : IntWave := ⟨r.p, r.q, (r.c1, r.c2), [(r.a1, r.a1'), (r.a2, r.a2'), (r.a3, r.a3')], [(r.b1, r.b1'), (r.b2, r.b2'), (r.b3, r.b3')]⟩

def onCI (c : CI) (K : ℤ → ℤ → Bool) : Bool := @CI.rec (fun _ => Bool) (fun x y => K x y) c

theorem onCI_eq (c : CI) (K : ℤ → ℤ → Bool) : onCI c K = K c.re c.im := by cases c; rfl

def nthC (l : List CI) (n : ℕ) : CI :=
  @List.rec CI (fun _ => ℕ → CI) (fun _ => CI.one) (fun a _ ih n => @Nat.rec (fun _ => CI) a (fun k _ => ih k) n) l n

theorem nthC_eq (l : List CI) : ∀ n : ℕ, nthC l n = l.getD n CI.one := by
  induction l with
  | nil => exact fun n => rfl
  | cons a l ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n

def pickF (l : List CI) (p : ℤ) (K : ℤ → ℤ → Bool) : Bool :=
  @Int.rec (fun _ => Bool) (fun n => onCI (nthC l n) K) (fun n => onCI (nthC l (Nat.succ n)) fun x y : ℤ => letZ (zneg y) fun y : ℤ => K x y) p

theorem pickF_eq (l : List CI) (p : ℤ) (K : ℤ → ℤ → Bool) : pickF l p K = K (pick l p).re (pick l p).im := by
  cases p with
  | ofNat n =>
    have h : pickF l (Int.ofNat n) K = onCI (nthC l n) K := rfl
    rw [h, onCI_eq, nthC_eq]
    rfl
  | negSucc n =>
    have h : pickF l (Int.negSucc n) K = onCI (nthC l (Nat.succ n)) fun x y : ℤ => letZ (zneg y) fun y : ℤ => K x y := rfl
    rw [h, onCI_eq, nthC_eq, letZ_eq, zneg_eq]
    rfl

def sinF (f a c s : ℤ) (K : ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zmu a a) fun a2 : ℤ => letZ (zmu a c) fun s1 : ℤ => letZ (zneg (zadd (zmu a2 s) (zmu f c))) fun s2 : ℤ =>
    letZ (zsub (zml 3 (zmu (zmu a f) s)) (zmu (zadd (zmu a2 a) a) c)) fun s3 : ℤ =>
      letZ (zadd (zmu (zsub (zadd (zmu a2 a2) (zml 4 a2)) (zml 3 (zmu f f))) s) (zmu (zadd (zml 6 (zmu a2 f)) f) c)) fun s4 : ℤ => K s1 s2 s3 s4

theorem sinF_eq (f a c s : ℤ) (K : ℤ → ℤ → ℤ → ℤ → Bool) :
    sinF f a c s K = K (sinJ f a c s).s1 (sinJ f a c s).s2 (sinJ f a c s).s3 (sinJ f a c s).s4 := by
  simp only [sinF, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zneg_eq]
  rfl

def polF (c3 s3 S0 S1 S2 S3 S4 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zmu c3 S0) fun C0 : ℤ => letZ (zmu c3 S1) fun C1 : ℤ => letZ (zmu c3 S2) fun C2 : ℤ => letZ (zmu s3 S0) fun D0 : ℤ => letZ (zmu s3 S1) fun D1 : ℤ =>
  letZ (zml 3 C0) fun N0 : ℤ => letZ (zdv N0 s3) fun P0 : ℤ => letZ (zmu c3 P0) fun G0 : ℤ =>
  letZ (zsub (zml 3 (zsub C1 (zml 3 D0))) (zml 3 G0)) fun N1 : ℤ => letZ (zdv N1 s3) fun P1 : ℤ => letZ (zmu c3 P1) fun G1 : ℤ =>
  letZ (zsub (zml 3 (zsub (zsub C2 (zml 6 D1)) (zml 9 C0))) (zsub (zml 6 G1) (zml 9 N0))) fun N2 : ℤ => letZ (zdv N2 s3) fun P2 : ℤ =>
  letZ (zsub (zml 3 (zadd (zsub (zsub (zmu c3 S3) (zml 9 (zmu s3 S2))) (zml 27 C1)) (zml 27 D0)))
    (zsub (zsub (zml 9 (zmu c3 P2)) (zml 27 N1)) (zml 27 G0))) fun N3 : ℤ => letZ (zdv N3 s3) fun P3 : ℤ =>
  letZ (zdv (zsub (zml 3 (zadd (zadd (zsub (zsub (zmu c3 S4) (zml 12 (zmu s3 S3))) (zml 54 C2)) (zml 108 D1)) (zml 81 C0)))
    (zadd (zsub (zsub (zml 12 (zmu c3 P3)) (zml 54 N2)) (zml 108 G1)) (zml 81 N0))) s3) fun P4 : ℤ => K P0 P1 P2 P3 P4

theorem polF_eq (c3 s3 : ℤ) (S : SJ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : polF c3 s3 S.s0 S.s1 S.s2 S.s3 S.s4 K =
    K (polJ c3 s3 S).s0 (polJ c3 s3 S).s1 (polJ c3 s3 S).s2 (polJ c3 s3 S).s3 (polJ c3 s3 S).s4 := by
  simp only [polF, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zdv_eq]
  rfl

def partF (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  letZ (zadd (zmul a1 x6) (zmul b1 y6)) fun X1 : ℤ => letZ (zsub (zmul b1 x6) (zmul a1 y6)) fun Y1 : ℤ =>
  letZ (zadd (zmul a2 x12) (zmul b2 y12)) fun X2 : ℤ => letZ (zsub (zmul b2 x12) (zmul a2 y12)) fun Y2 : ℤ =>
  letZ (zadd (zmul a3 x18) (zmul b3 y18)) fun X3 : ℤ => letZ (zsub (zmul b3 x18) (zmul a3 y18)) fun Y3 : ℤ =>
  letZ (zadd (zadd X1 X2) X3) fun T0 : ℤ => letZ (zadd (zadd (zml 6 Y1) (zml 12 Y2)) (zml 18 Y3)) fun T1 : ℤ =>
  letZ (zneg (zadd (zadd (zml 36 X1) (zml 144 X2)) (zml 324 X3))) fun T2 : ℤ =>
  letZ (zneg (zadd (zadd (zml 216 Y1) (zml 1728 Y2)) (zml 5832 Y3))) fun T3 : ℤ =>
  letZ (zadd (zadd (zml 1296 X1) (zml 20736 X2)) (zml 104976 X3)) fun T4 : ℤ =>
    K (zadd (zmul c P0) (zmu T0 S0))
      (zadd (zadd (zmul c P1) (zmu T1 S0)) (zmu T0 S1))
      (zadd (zadd (zadd (zmul c P2) (zmu T2 S0)) (zml 2 (zmu T1 S1))) (zmu T0 S2))
      (zadd (zadd (zadd (zadd (zmul c P3) (zmu T3 S0)) (zml 3 (zmu T2 S1))) (zml 3 (zmu T1 S2))) (zmu T0 S3))
      (zadd (zadd (zadd (zadd (zadd (zmul c P4) (zmu T4 S0)) (zml 4 (zmu T3 S1))) (zml 6 (zmu T2 S2))) (zml 4 (zmu T1 S3))) (zmu T0 S4))

theorem partF_eq (nd : Node) (S P : SJ) (c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) :
    partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im S.s0 S.s1 S.s2 S.s3 S.s4 P.s0 P.s1 P.s2 P.s3 P.s4 c a1 a2 a3 b1 b2 b3 K =
      K (partJ nd S P c a1 a2 a3 b1 b2 b3).s0 (partJ nd S P c a1 a2 a3 b1 b2 b3).s1 (partJ nd S P c a1 a2 a3 b1 b2 b3).s2
        (partJ nd S P c a1 a2 a3 b1 b2 b3).s3 (partJ nd S P c a1 a2 a3 b1 b2 b3).s4 := by
  simp only [partF, letZ_eq, zsub_eq, zadd_eq, zmul_eq, zmu_eq, zml_eq, zneg_eq]
  rfl

/-- `c + b` where `2^(c+b) ≤ X`, else `c`. -/
def lgS (X b c : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) c (Nat.add c b) (Nat.ble (Nat.pow 2 (Nat.add c b)) X)

/-- `Nat.log2` (slow in the kernel) by a binary search below 256, checked by two comparisons. -/
def lgF (X : ℕ) (K : ℕ → Bool) : Bool :=
  letN (lgS X 128 0) fun c : ℕ => letN (lgS X 64 c) fun c : ℕ => letN (lgS X 32 c) fun c : ℕ => letN (lgS X 16 c) fun c : ℕ =>
  letN (lgS X 8 c) fun c : ℕ => letN (lgS X 4 c) fun c : ℕ => letN (lgS X 2 c) fun c : ℕ => letN (lgS X 1 c) fun c : ℕ =>
    K (@Bool.rec (fun _ => ℕ) (Nat.log2 X) (@Bool.rec (fun _ => ℕ) (Nat.log2 X) c (Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)))) (Nat.ble (Nat.pow 2 c) X))

theorem lg_check (X c : ℕ) : @Bool.rec (fun _ => ℕ) (Nat.log2 X) (@Bool.rec (fun _ => ℕ) (Nat.log2 X) c
    (Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)))) (Nat.ble (Nat.pow 2 c) X) = Nat.log2 X := by
  cases h1 : Nat.ble (Nat.pow 2 c) X with
  | false => rfl
  | true => cases h2 : Nat.ble (Nat.succ X) (Nat.pow 2 (Nat.succ c)) with
    | false => rfl
    | true =>
      have k1 : 2 ^ c ≤ X := Nat.le_of_ble_eq_true h1
      have k2 : X < 2 ^ (c + 1) := Nat.le_of_ble_eq_true h2
      have h0 : X ≠ 0 := by
        have : 0 < 2 ^ c := by positivity
        omega
      exact ((Nat.log2_eq_iff h0).2 ⟨k1, k2⟩).symm

theorem lgF_eq (X : ℕ) (K : ℕ → Bool) : lgF X K = K (Nat.log2 X) := by
  simp only [lgF, letN_eq]
  rw [lg_check]

/-- An upper bound of `√(a² + b²)`: four steps of Newton's method. -/
def modF (δ : ℕ) (x y : ℤ) (K : ℕ → Bool) : Bool :=
  letN (Nat.add (Nat.div (zabs x) 1152921504606846976) δ) fun a : ℕ => letN (Nat.add (Nat.div (zabs y) 1152921504606846976) δ) fun b : ℕ =>
  letN (Nat.add (Nat.mul a a) (Nat.mul b b)) fun X : ℕ => lgF X fun L : ℕ => letN (Nat.pow 2 (Nat.add (Nat.div L 2) 1)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => K a

theorem modF_eq (δ : ℕ) (x y : ℤ) (K : ℕ → Bool) : modF δ x y K = K (modB δ x y) := by
  simp only [modF, letN_eq, zabs_eq, lgF_eq]
  rfl

def waveF (nd : Node) (r : FW) (K : B5 → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3
    fun u0 u1 u2 u3 u4 : ℤ =>
  partF nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3'
    fun v0 v1 v2 v3 v4 : ℤ =>
  modF 4 u0 v0 fun n0 : ℕ => modF 4 u1 v1 fun n1 : ℕ => modF 512 u2 v2 fun n2 : ℕ => modF 2097152 u3 v3 fun n3 : ℕ =>
  modF 8589934592 u4 v4 fun n4 : ℕ => K ⟨n0, n1, n2, n3, n4⟩

theorem waveF_eq (nd : Node) (r : FW) (K : B5 → Bool) : waveF nd r K = K (waveJ nd r.toWave) := by
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [waveF, pickF_eq, pickF_eq, cmF_eq]
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2]
  rw [sinF_eq]
  refine (polF_eq nd.z3.re nd.z3.im (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) _).trans ?_
  refine (partF_eq nd (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) (polJ nd.z3.re nd.z3.im _) _ _ _ _ _ _ _ _).trans ?_
  refine (partF_eq nd (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) (polJ nd.z3.re nd.z3.im _) _ _ _ _ _ _ _ _).trans ?_
  rw [modF_eq, modF_eq, modF_eq, modF_eq, modF_eq]
  rfl

/- ### The sums and the comparison -/

/-- The five numbers of every wave. -/
def esF (nd : Node) (T : List FW) : (List B5 → Bool) → Bool :=
  @List.rec FW (fun _ => (List B5 → Bool) → Bool) (fun K => K List.nil) (fun r _ ih K => ih fun l : List B5 => waveF nd r fun b : B5 => K (List.cons b l)) T

theorem esF_eq (nd : Node) (T : List FW) : ∀ K : List B5 → Bool, esF nd T K = K (T.map fun r : FW => waveJ nd r.toWave) := by
  induction T with
  | nil => exact fun K => rfl
  | cons r T ih =>
    intro K
    have h : esF nd (r :: T) K = esF nd T fun l : List B5 => waveF nd r fun b : B5 => K (b :: l) := rfl
    rw [h, ih, waveF_eq]
    rfl

def getF (j : ℕ) (b : B5) : ℕ :=
  @Nat.rec (fun _ => ℕ) b.n0 (fun j _ => @Nat.rec (fun _ => ℕ) b.n1 (fun j _ => @Nat.rec (fun _ => ℕ) b.n2 (fun j _ => @Nat.rec (fun _ => ℕ) b.n3
    (fun _ _ => b.n4) j) j) j) j

theorem getF_eq (j : ℕ) (b : B5) : getF j b = b.get j := by
  rcases j with _ | _ | _ | _ | j <;> rfl

def dotF (j : ℕ) (W : List ℕ) (es : List B5) : ℕ :=
  @List.rec ℕ (fun _ => List B5 → ℕ) (fun _ => 0)
    (fun w _ ih bs => @List.rec B5 (fun _ => ℕ) 0 (fun b bs _ => Nat.add (Nat.mul w (getF j b)) (ih bs)) bs) W es

theorem dotF_eq (j : ℕ) (W : List ℕ) : ∀ es : List B5, dotF j W es = dotJ j W es := by
  induction W with
  | nil => exact fun es => by simp only [dotJ]; rfl
  | cons w W ih =>
    intro es
    cases es with
    | nil => simp only [dotJ]; rfl
    | cons b es =>
      have h : dotF j (w :: W) (b :: es) = Nat.add (Nat.mul w (getF j b)) (dotF j W es) := rfl
      rw [h, ih, getF_eq]
      simp only [dotJ]

def andF (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a

theorem andF_eq (a b : Bool) : andF a b = (a && b) := by cases a <;> rfl

def keysF (keys : List Key) (e : ℕ) (es : List B5) : Bool :=
  @List.rec Key (fun _ => Bool) true (fun κ _ ih => andF (Nat.ble (Nat.add (dotF κ.j κ.W es) (Nat.mul e κ.M)) κ.C) ih) keys

theorem keysF_eq (keys : List Key) (e : ℕ) (es : List B5) :
    keysF keys e es = keys.all fun κ : Key => Nat.ble (Nat.add (dotJ κ.j κ.W es) (Nat.mul e κ.M)) κ.C := by
  induction keys with
  | nil => rfl
  | cons κ keys ih =>
    have h : keysF (κ :: keys) e es = andF (Nat.ble (Nat.add (dotF κ.j κ.W es) (Nat.mul e κ.M)) κ.C) (keysF keys e es) := rfl
    rw [h, ih, andF_eq, dotF_eq, List.all_cons]

/-- **The check of one direction.** -/
def nodeF (T : List FW) (keys : List Key) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Node => andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im))
    (letN (Nat.mul n.2 n.2) fun e : ℕ => esF nd T fun es : List B5 => keysF keys e es)

theorem nodeF_eq (T : List FW) (keys : List Key) (n : ℤ × ℕ) : nodeF T keys n = nodeOK (T.map FW.toWave) keys n := by
  rw [nodeF, mkF_eq, andF_eq, letN_eq, esF_eq, keysF_eq, zabs_eq, nodeOK]
  simp only [List.map_map]
  rfl

/-- The check of a list of directions. -/
def allF (T : List FW) (keys : List Key) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (nodeF T keys n) ih) l

theorem allF_ok {T : List FW} {keys : List Key} {l : List (ℤ × ℕ)} (h : allF T keys l = true) : ∀ n ∈ l, nodeOK (T.map FW.toWave) keys n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : allF T keys (a :: l) = andF (nodeF T keys a) (allF T keys l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true, nodeF_eq] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih h.2 n hn

end

end E99Hoop.Slim.S04.FB_
