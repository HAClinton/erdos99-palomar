module

public import E99Hoop.Slim.S04.LevelStmt
public import E99Hoop.Cert.TreeCheck

@[expose] public section

/-!
# The level design: records cover all sorted shapes

* `LvT`: the tree of cuts with its leaves: out, tip, second-order leaf (8 points), strip, strip from a level with margin 0, zero box, weighted strip;
* `hasR`, `covB`, `tipRB`: the kernel functions; the records stand in a search tree by a hash of their level (`Cov_.insRecs`);
* a strip has the records of its two levels over the whole rectangle, so every point has one a-line at its own `(b₁, b₂)`: only the loss `A` in `a` counts.
  With the margins `κ²A` and `(2 - κ)²A` at the two ends the margin 0 is left on the line (`Cov_.bend`): `κ = 1` is `s`, `κ = 0` is `y`, `κ = k/64` is `q k`;
* `cov_of_covB`: one box, with records of its own; `Cov.a`, `Cov.u`, `Cov.v` join boxes; **`sortedCert_of_records`**: everything in one tree;
  `sortedCert_of_cov`: the same from boxes checked apart.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

/- ### The kernel functions -/

/-- The tree of cuts. `o`: no sorted shape; `t`: within the last level round the unit triangle; `l`: eight corners as points, all three losses; `s`: strip, both
records with the margin `A`; `y`: strip, the record at `a₀` with the margin 0, the one at `a₁` with `4A`; `z`: the box at the zero shape, seven corners as points;
`q k`: strip, the margins `k²A/4096` at `a₀` and `(128 - k)²A/4096` at `a₁`, `k ≤ 128`; `a`, `u`, `v`: cuts at the number `x`. -/
inductive LvT where
  | o : LvT
  | t : LvT
  | l : LvT
  | s : LvT
  | y : LvT
  | z : LvT
  | q (k : Nat) : LvT
  | a (x : Nat) (l r : LvT) : LvT
  | u (x : Nat) (l r : LvT) : LvT
  | v (x : Nat) (l r : LvT) : LvT

namespace Cov_

/-- Records in a search tree; `h`: a hash of the level. -/
inductive RT where
  | nil : RT
  | node (h a u₀ u₁ v₀ v₁ m : Nat) (l r : RT) : RT

def lvH (a : Nat) : Nat := Nat.mod (Nat.mul (Nat.succ a) 1583458089876325171) 2305843009213693951

def insR (h a u₀ u₁ v₀ v₁ m : Nat) (t : RT) : RT :=
  @RT.rec (fun _ => RT) (RT.node h a u₀ u₁ v₀ v₁ m RT.nil RT.nil)
    (fun h' a' p₀ p₁ q₀ q₁ m' l r il ir => @Bool.rec (fun _ => RT) (RT.node h' a' p₀ p₁ q₀ q₁ m' l ir) (RT.node h' a' p₀ p₁ q₀ q₁ m' il r) (Nat.ble h h')) t

/-- A record at the level `a` that contains the rectangle, with a margin of at least `m`. -/
def findR (t : RT) (h a u₀ u₁ v₀ v₁ m : Nat) : Bool :=
  @RT.rec (fun _ => Bool) false
    (fun h' a' p₀ p₁ q₀ q₁ m' _ _ il ir => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) ir il (Nat.ble h h'))
      (orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁)))) il) (Nat.beq h h')) t

def hasT (t : RT) (a u₀ u₁ v₀ v₁ m : Nat) : Bool := letN m (fun m : Nat => letN (lvH a) (fun h : Nat => findR t h a u₀ u₁ v₀ v₁ m))

/-- The fields are evaluated first, so a record may stand as a term (`Pan.toRec`). -/
def insRecs (R : List Rec) : RT :=
  @List.rec Rec (fun _ => RT) RT.nil (fun r _ ih => letN r.a (fun a : Nat => letN r.u₀ (fun u₀ : Nat => letN r.u₁ (fun u₁ : Nat => letN r.v₀ (fun v₀ : Nat =>
    letN r.v₁ (fun v₁ : Nat => letN r.m (fun m : Nat => letN (lvH a) (fun h : Nat => insR h a u₀ u₁ v₀ v₁ m ih)))))))) R

variable (K : LConst)

/-- The box and its loss in the direction `a` alone. -/
def withA (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) (f : Nat → Bool) : Bool :=
  andB (andB (insideB a₀ a₁ u₀ u₁ v₀ v₁)
      (andB (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) u₁))))) (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) v₁)))))))
    (letN (sqN (Nat.sub a₁ a₀) (bA K a₀ a₁ u₀ u₁ v₀ v₁)) f)

def stripS (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ A) (hasT S a₁ u₀ u₁ v₀ v₁ A))

def stripY (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ 0) (hasT S a₁ u₀ u₁ v₀ v₁ (Nat.mul 4 A)))

def stripQ (S : RT) (k a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (Nat.ble k 128) (withA K a₀ a₁ u₀ u₁ v₀ v₁ (fun A : Nat => andB (hasT S a₀ u₀ u₁ v₀ v₁ (cmN (Nat.mul k k) 4096 A))
    (hasT S a₁ u₀ u₁ v₀ v₁ (cmN (Nat.mul (Nat.sub 128 k) (Nat.sub 128 k)) 4096 A))))

def leafR (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat => letN (Nat.add (Nat.add A U) V) (fun m : Nat =>
    andB (andB (andB (hasT S a₀ u₀ u₀ v₀ v₀ m) (hasT S a₀ u₀ u₀ v₁ v₁ m)) (andB (hasT S a₀ u₁ u₁ v₀ v₀ m) (hasT S a₀ u₁ u₁ v₁ v₁ m)))
      (andB (andB (hasT S a₁ u₀ u₀ v₀ v₀ m) (hasT S a₁ u₀ u₀ v₁ v₁ m)) (andB (hasT S a₁ u₁ u₁ v₀ v₀ m) (hasT S a₁ u₁ u₁ v₁ v₁ m)))))

def zeroR (S : RT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.beq a₀ 0) (andB (Nat.beq u₀ 0) (Nat.beq v₀ 0)))
    (withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat =>
      andB (andB (hasT S a₁ 0 0 0 0 (Nat.mul 4 A)) (andB (hasT S 0 u₁ u₁ 0 0 (Nat.mul 4 U)) (hasT S 0 0 0 v₁ v₁ (Nat.mul 4 V))))
        (andB (andB (hasT S a₁ u₁ u₁ 0 0 (Nat.mul 4 (Nat.add A U))) (hasT S a₁ 0 0 v₁ v₁ (Nat.mul 4 (Nat.add A V))))
          (andB (hasT S 0 u₁ u₁ v₁ v₁ (Nat.mul 4 (Nat.add U V))) (hasT S a₁ u₁ u₁ v₁ v₁ (Nat.mul 4 (Nat.add (Nat.add A U) V)))))))

def covT (w : Nat) (S : RT) (T : LvT) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @LvT.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a₀ _ u₀ _ v₀ v₁ => outB a₀ u₀ v₀ v₁) (fun a₀ _ _ _ _ _ => Nat.ble 1048576 (Nat.add a₀ w)) (leafR K S) (stripS K S) (stripY K S) (zeroR K S) (stripQ K S)
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)) T

end Cov_

/-- There is a record at the level `a` that contains the rectangle `[u₀, u₁] × [v₀, v₁]`, with a margin of at least `m`. -/
def hasR (R : List Rec) (a u₀ u₁ v₀ v₁ m : Nat) : Bool := Cov_.hasT (Cov_.insRecs R) a u₀ u₁ v₀ v₁ m

/-- **The check of a box** `[a₀, a₁] × [u₀, u₁] × [v₀, v₁]` with the tree `T` and the records `R`. -/
def covB (K : LConst) (w : Nat) (R : List Rec) (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool := Cov_.covT K w (Cov_.insRecs R) T a₀ a₁ u₀ u₁ v₀ v₁

/-- **The check of the unit triangle:** the points `(0, 0)`, `(0, w)`, `(w, w)` of the level `2^20 - w`, each with the margin `tipN K w`. -/
def tipRB (K : LConst) (w : Nat) (R : List Rec) : Bool :=
  andB (andB (Nat.ble 1 w) (andB (Nat.ble w 256) (Nat.ble 1 (cosq (RN (Nat.sub 1048576 w))))))
    (letN (Nat.sub 1048576 w) (fun a : Nat => letN (tipN K w) (fun m : Nat =>
      andB (hasR R a 0 0 0 0 m) (andB (hasR R a 0 0 w w m) (hasR R a w w w w m)))))

/-- All sorted shapes of a box have the margin 0. -/
def Cov (Φ : ℝ² → ℝ² → ℝ) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ) : Prop :=
  ∀ x y z : ℝ, Tree_.Mem ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ x y z → 0 ≤ x → 0 ≤ y → y ≤ z → z ≤ π / 2 - 3 * x - y - z → Tree_.RClaim Φ x y z 0

/- ### The lookups -/

namespace Cov_

open Tree_

theorem claim_sub {Φ : ℝ² → ℝ² → ℝ} {r s : Rec} (h : r.Claim Φ) (ha : s.a = r.a) (hm : s.m ≤ r.m) (h0 : r.u₀ ≤ s.u₀) (h1 : s.u₁ ≤ r.u₁)
    (h2 : r.v₀ ≤ s.v₀) (h3 : s.v₁ ≤ r.v₁) : s.Claim Φ := by
  intro y z y0 y1 z0 z1 hs
  rw [ha] at hs ⊢
  have hm' : (s.m : ℝ) ≤ (r.m : ℝ) := by exact_mod_cast hm
  exact RClaim.mono (h y z ((ang_mono h0).trans y0) (y1.trans (ang_mono h1)) ((ang_mono h2).trans z0) (z1.trans (ang_mono h3)) hs)
    (div_le_div_of_nonneg_right hm' (by positivity))

/-- Every node satisfies `p`. -/
def RAll (p : Rec → Prop) : RT → Prop
  | .nil => True
  | .node _ a u₀ u₁ v₀ v₁ m l r => p ⟨a, u₀, u₁, v₀, v₁, m⟩ ∧ RAll p l ∧ RAll p r

theorem insR_all {p : Rec → Prop} {h a u₀ u₁ v₀ v₁ m : ℕ} (hp : p ⟨a, u₀, u₁, v₀, v₁, m⟩) : ∀ t : RT, RAll p t → RAll p (insR h a u₀ u₁ v₀ v₁ m t)
  | .nil, _ => ⟨hp, trivial, trivial⟩
  | .node h' a' p₀ p₁ q₀ q₁ m' l r, ht => by
    have e : insR h a u₀ u₁ v₀ v₁ m (RT.node h' a' p₀ p₁ q₀ q₁ m' l r) =
        @Bool.rec (fun _ => RT) (RT.node h' a' p₀ p₁ q₀ q₁ m' l (insR h a u₀ u₁ v₀ v₁ m r)) (RT.node h' a' p₀ p₁ q₀ q₁ m' (insR h a u₀ u₁ v₀ v₁ m l) r)
          (Nat.ble h h') := rfl
    rw [e]
    cases Nat.ble h h'
    · exact ⟨ht.1, ht.2.1, insR_all hp r ht.2.2⟩
    · exact ⟨ht.1, insR_all hp l ht.2.1, ht.2.2⟩

theorem insRecs_all {p : Rec → Prop} : ∀ R : List Rec, (∀ r ∈ R, p r) → RAll p (insRecs R)
  | [], _ => trivial
  | r :: R, h => by
    have h1 : p r := h r List.mem_cons_self
    have h2 := insR_all (h := lvH r.a) (a := r.a) (u₀ := r.u₀) (u₁ := r.u₁) (v₀ := r.v₀) (v₁ := r.v₁) (m := r.m) h1 _
      (insRecs_all R fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    have e : insRecs (r :: R) = letN r.a (fun a : ℕ => letN r.u₀ (fun u₀ : ℕ => letN r.u₁ (fun u₁ : ℕ => letN r.v₀ (fun v₀ : ℕ =>
      letN r.v₁ (fun v₁ : ℕ => letN r.m (fun m : ℕ => letN (lvH a) (fun h : ℕ => insR h a u₀ u₁ v₀ v₁ m (insRecs R)))))))) := rfl
    rw [e]
    simp only [letN_eq]
    exact h2

theorem findR_ok {Φ : ℝ² → ℝ² → ℝ} {h a u₀ u₁ v₀ v₁ m : ℕ} : ∀ t : RT, RAll (fun r : Rec => r.Claim Φ) t → findR t h a u₀ u₁ v₀ v₁ m = true →
    Rec.Claim Φ ⟨a, u₀, u₁, v₀, v₁, m⟩
  | .nil, _, hf => absurd (show false = true from hf) Bool.false_ne_true
  | .node h' a' p₀ p₁ q₀ q₁ m' l r, ht, hf => by
    have e : findR (.node h' a' p₀ p₁ q₀ q₁ m' l r) h a u₀ u₁ v₀ v₁ m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (findR r h a u₀ u₁ v₀ v₁ m) (findR l h a u₀ u₁ v₀ v₁ m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
            (findR l h a u₀ u₁ v₀ v₁ m)) (Nat.beq h h') := rfl
    rw [e] at hf
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findR_ok r ht.2.2 hf
      · rw [h2] at hf
        exact findR_ok l ht.2.1 hf
    · rw [h1] at hf
      have hf' : orB (andB (andB (Nat.beq a a') (Nat.ble m m')) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
          (findR l h a u₀ u₁ v₀ v₁ m) = true := hf
      rcases orB_iff.1 hf' with hn | hl
      · obtain ⟨k1, k2⟩ := andB_iff.1 hn
        obtain ⟨k3, k4⟩ := andB_iff.1 k1
        obtain ⟨k5, k6⟩ := andB_iff.1 k2
        obtain ⟨k7, k8⟩ := andB_iff.1 k5
        obtain ⟨k9, k10⟩ := andB_iff.1 k6
        exact claim_sub ht.1 (Nat.eq_of_beq_eq_true k3) (ble_iff.1 k4) (ble_iff.1 k7) (ble_iff.1 k8) (ble_iff.1 k9) (ble_iff.1 k10)
      · exact findR_ok l ht.2.1 hl

section leaves

variable {ws : List WaveCoef} {C : StepConst} {K : LConst} {S : RT} {w : ℕ}

theorem hasT_ok {Φ : ℝ² → ℝ² → ℝ} (hS : RAll (fun r : Rec => r.Claim Φ) S) {a u₀ u₁ v₀ v₁ m : ℕ} (h : hasT S a u₀ u₁ v₀ v₁ m = true) :
    Rec.Claim Φ ⟨a, u₀, u₁, v₀, v₁, m⟩ := by
  unfold hasT at h
  simp only [letN_eq] at h
  exact findR_ok S hS h

/-- A record that is looked up as a point. -/
theorem hasT_pt {Φ : ℝ² → ℝ² → ℝ} (hS : RAll (fun r : Rec => r.Claim Φ) S) {a u v m : ℕ} (hs : 3 * a + u + v ≤ 3 * 2 ^ 20) (h : hasT S a u u v v m = true)
    {x : ℝ} (hx : x ≤ (m : ℝ) / 2 ^ 60) : NClaim Φ a u v x := by
  have k := ang_mono hs
  rw [ang_add, ang_add, ang_mul, ang_mul, ang_full] at k
  push_cast at k
  have h1 : RClaim Φ (ang a) (ang u) (ang v) ((m : ℝ) / 2 ^ 60) := hasT_ok hS h (ang u) (ang v) le_rfl le_rfl le_rfl le_rfl (by linarith)
  exact RClaim.mono h1 hx

/-- The box and its loss in the direction `a`. -/
theorem withA_ok (hK : K.Is C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → Bool} (h : withA K a₀ a₁ u₀ u₁ v₀ v₁ f = true) :
    Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ∧ ∃ A : ℕ, f A = true ∧ Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ (A : ℝ) / 2 ^ 60 := by
  unfold withA at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨h5, h6⟩ := andB_iff.1 h4
  rw [letN_eq] at h2
  have hin := insideB_ok h3
  have hbox : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    obtain ⟨ha, hu, hv, hs, hau, hav⟩ := hin
    refine ⟨ha, hu, hv, ?_, ?_, ?_⟩ <;> norm_num <;> assumption
  exact ⟨hbox, _, h2, sqN_ok (bA_up hK hin (ble_iff.1 h5) (ble_iff.1 h6))⟩

/- ### Strips -/

/-- **The margins `κ²L` and `(2 - κ)²L` at the ends of a line leave the margin 0,** when `L` is lost in the middle: with `t` the place on the line,
`(1 - t)κ² + t(2 - κ)² - 4t(1 - t) = (κ - 2t)²`. -/
theorem bend {m₀ m₁ L M p q x κ : ℝ} (hpq : p < q) (h0 : p ≤ x) (h1 : x ≤ q) (hM : 0 ≤ M) (hL : (q - p) ^ 2 / 8 * M ≤ L) (e0 : κ ^ 2 * L ≤ m₀)
    (e1 : (2 - κ) ^ 2 * L ≤ m₁) : 0 ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x - p := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = q - x := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ew : q - p = s + r := by linarith
  rw [← hs, ← hr, ew]
  rw [ew] at hw hL
  rw [sub_nonneg, le_div_iff₀ hw]
  have k1 : s * r * 4 * ((s + r) ^ 2 / 8 * M) ≤ s * r * 4 * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have k2 : r * (κ ^ 2 * L) + s * ((2 - κ) ^ 2 * L) ≤ r * m₀ + s * m₁ :=
    add_le_add (mul_le_mul_of_nonneg_left e0 hr0) (mul_le_mul_of_nonneg_left e1 hs0)
  have k3 := mul_le_mul_of_nonneg_right k2 hw.le
  have k4 : 0 ≤ L * (r * κ - s * (2 - κ)) ^ 2 := by positivity
  have i1 : (r * (κ ^ 2 * L) + s * ((2 - κ) ^ 2 * L)) * (s + r) = L * (r * κ - s * (2 - κ)) ^ 2 + s * r * 4 * L := by ring
  have i2 : M * (s * r) / 2 * (s + r) * (s + r) = s * r * 4 * ((s + r) ^ 2 / 8 * M) := by ring
  refine le_of_mul_le_mul_right ?_ hw
  rw [i2]
  linarith

/-- **A strip:** a record at each of the two levels, over the whole rectangle. -/
theorem strip_cov (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (hin : Box.Inside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩) {L κ : ℝ} {m₀ m₁ : ℕ} (hL : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤ L) (e0 : κ ^ 2 * L ≤ (m₀ : ℝ) / 2 ^ 60)
    (e1 : (2 - κ) ^ 2 * L ≤ (m₁ : ℝ) / 2 ^ 60) (c0 : Rec.Claim (tablePhi ws) ⟨a₀, u₀, u₁, v₀, v₁, m₀⟩) (c1 : Rec.Claim (tablePhi ws) ⟨a₁, u₀, u₁, v₀, v₁, m₁⟩) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz _
  have hpi := Real.pi_pos
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  have hx1 : x ≤ ang a₁ := hm.x1
  have hy0 : ang u₀ ≤ y := lower hy hm.y0
  have hy1 : y ≤ ang u₁ := hm.y1
  have hz0 : ang v₀ ≤ z := lower (hy.trans hyz) hm.z0
  have hz1 : z ≤ ang v₁ := hm.z1
  have hin' := inside_real hin
  simp only at hin'
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hin'
  have a0 := Tree_.ang_nonneg a₀
  have u0 := Tree_.ang_nonneg u₀
  have v0 := Tree_.ang_nonneg v₀
  have r0 : RClaim (tablePhi ws) (ang a₀) y z ((m₀ : ℝ) / 2 ^ 60) := c0 y z hy0 hy1 hz0 hz1 (by change 3 * ang a₀ + y + z ≤ π / 2; linarith)
  have r1 : RClaim (tablePhi ws) (ang a₁) y z ((m₁ : ℝ) / 2 ^ 60) := c1 y z hy0 hy1 hz0 hz1 (by change 3 * ang a₁ + y + z ≤ π / 2; linarith)
  have h := hA (π / 6 + ang a₀) (π / 6 + ang a₁) y z (ang u₁) (ang v₁) (ang u₀ + ang v₀) (ang u₁ + ang v₁) _ _
    (by linarith) (by linarith) (by linarith) hy1 (by linarith) hz1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) r0 r1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine bend (L := L) (κ := κ) (by linarith) (by linarith) (by linarith) (boundA_nonneg hC hF (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) (le_trans (le_of_eq ?_) hL) e0 e1
  rw [Box.lossA]
  simp only
  rw [ang_sub hin.1.le, show π / 6 + ang a₁ - (π / 6 + ang a₀) = ang a₁ - ang a₀ by ring]

theorem cast_mul4 (n : ℕ) : ((Nat.mul 4 n : ℕ) : ℝ) = 4 * n := by
  have e : Nat.mul 4 n = 4 * n := rfl
  rw [e]
  push_cast
  rfl

theorem stripS_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripS K S a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  exact strip_cov hC hF hA hin (κ := 1) hL (le_of_eq (by ring)) (le_of_eq (by ring)) (hasT_ok hS c0) (hasT_ok hS c1)

theorem stripY_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripY K S a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  refine strip_cov hC hF hA hin (κ := 0) hL (le_of_eq ?_) (le_of_eq ?_) (hasT_ok hS c0) (hasT_ok hS c1)
  · rw [Nat.cast_zero]
    ring
  · rw [cast_mul4]
    ring

theorem cmN_ge (c A : ℕ) : (c : ℝ) / 4096 * ((A : ℝ) / 2 ^ 60) ≤ ((cmN c 4096 A : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul c A) 4096 (by norm_num)
  have e : ((Nat.mul c A : ℕ) : ℝ) = (c : ℝ) * A := Nat.cast_mul c A
  rw [e] at h1
  have h2 : (c : ℝ) * A / 4096 ≤ ((cmN c 4096 A : ℕ) : ℝ) := by exact_mod_cast h1
  calc (c : ℝ) / 4096 * ((A : ℝ) / 2 ^ 60) = (c : ℝ) * A / 4096 / 2 ^ 60 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h2 (by positivity)

theorem stripQ_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
    {k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : stripQ K S k a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hk, h'⟩ := andB_iff.1 h
  have hk' : k ≤ 128 := ble_iff.1 hk
  obtain ⟨hin, A, hf, hL⟩ := withA_ok hK h'
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  refine strip_cov hC hF hA hin (κ := (k : ℝ) / 64) hL (le_trans (le_of_eq ?_) (cmN_ge _ _)) (le_trans (le_of_eq ?_) (cmN_ge _ _)) (hasT_ok hS c0) (hasT_ok hS c1)
  · have e : ((Nat.mul k k : ℕ) : ℝ) = (k : ℝ) * k := Nat.cast_mul k k
    rw [e]
    ring
  · have e1 : ((Nat.sub 128 k : ℕ) : ℝ) = 128 - k := by
      have e2 : ((128 - k : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - k := Nat.cast_sub hk'
      rw [Nat.cast_ofNat] at e2
      exact e2
    have e : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = (128 - k) * (128 - k) := by
      have e3 : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = ((Nat.sub 128 k : ℕ) : ℝ) * ((Nat.sub 128 k : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [e3, e1]
    rw [e]
    ring

/- ### The leaves with points -/

theorem leafR_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : leafR K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨hin, A, U, V, hf, hA', hU, hV⟩ := withLoss_ok hK h
  simp only [letN_eq, andB_iff] at hf
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, c7, c8⟩ := hf
  have hsum : Box.lossA C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossU C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ + Box.lossV C ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ ≤
      ((Nat.add (Nat.add A U) V : ℕ) : ℝ) / 2 ^ 60 := by
    have e : ((Nat.add (Nat.add A U) V : ℕ) : ℝ) = A + U + V := by
      have e' : Nat.add (Nat.add A U) V = A + U + V := rfl
      rw [e']
      push_cast
      rfl
    rw [e, add_div, add_div]
    linarith
  have hOK : Tree.OK (NClaim (tablePhi ws)) C 0 .leaf ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    refine ⟨hin, ?_⟩
    obtain ⟨i1, i2, i3, i4, -, -⟩ := hin
    simp only at i1 i2 i3 i4
    intro a ha u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
    rcases ha with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hasT_pt hS (by omega) (by assumption) hsum
  exact fun x y z hm hx hy hyz _ => leaf_claim hC hF hB hA hOK hm hx hy (hy.trans hyz)

theorem zeroR_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hS : RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : zeroR K S a₀ a₁ u₀ u₁ v₀ v₁ = true) :
    Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  unfold zeroR at h
  obtain ⟨hz, h'⟩ := andB_iff.1 h
  obtain ⟨z1, hz'⟩ := andB_iff.1 hz
  obtain ⟨z2, z3⟩ := andB_iff.1 hz'
  obtain ⟨hin, A, U, V, hf, hA', hU, hV⟩ := withLoss_ok hK h'
  simp only [andB_iff] at hf
  obtain ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7⟩ := hf
  have m4 : ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → 4 * x ≤ ((Nat.mul 4 n : ℕ) : ℝ) / 2 ^ 60 := by
    intro n x hx
    rw [cast_mul4, mul_div_assoc]
    linarith
  have pl : ∀ (n k : ℕ) (x y : ℝ), x ≤ (n : ℝ) / 2 ^ 60 → y ≤ (k : ℝ) / 2 ^ 60 → x + y ≤ ((Nat.add n k : ℕ) : ℝ) / 2 ^ 60 := by
    intro n k x y hx hy
    have e : ((Nat.add n k : ℕ) : ℝ) = n + k := Nat.cast_add n k
    rw [e, add_div]
    linarith
  have hOK : Tree.OK (NClaim (tablePhi ws)) C 0 .zero ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    have i4 : 3 * a₁ + u₁ + v₁ ≤ 3 * 2 ^ 20 := hin.2.2.2.1
    refine ⟨hin, Nat.eq_of_beq_eq_true z1, Nat.eq_of_beq_eq_true z2, Nat.eq_of_beq_eq_true z3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hasT_pt hS (by omega) c1 (m4 _ _ hA')
    · exact hasT_pt hS (by omega) c2 (m4 _ _ hU)
    · exact hasT_pt hS (by omega) c3 (m4 _ _ hV)
    · exact hasT_pt hS (by omega) c4 (m4 _ _ (pl _ _ _ _ hA' hU))
    · exact hasT_pt hS (by omega) c5 (m4 _ _ (pl _ _ _ _ hA' hV))
    · exact hasT_pt hS (by omega) c6 (m4 _ _ (pl _ _ _ _ hU hV))
    · exact hasT_pt hS (by omega) c7 (m4 _ _ (pl _ _ _ _ (pl _ _ _ _ hA' hU) hV))
  exact fun x y z hm hx hy hyz _ => zero_claim hC hF hB hA hOK hm hx hy (hy.trans hyz)

theorem outB_ok {Φ : ℝ² → ℝ² → ℝ} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : outB a₀ u₀ v₀ v₁ = true) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  have hO : Box.Outside ⟨a₀, a₁, u₀, u₁, v₀, v₁⟩ := by
    unfold outB at h
    rcases orB_iff.1 h with h' | h'
    · obtain ⟨h1, h2⟩ := andB_iff.1 h'
      exact Or.inl ⟨ble_iff.1 h1, ble_iff.1 h2⟩
    · obtain ⟨h1, h2⟩ := andB_iff.1 h'
      refine Or.inr ⟨ble_iff.1 h1, ?_⟩
      have h3 : 3145728 ≤ 3 * a₀ + u₀ + 2 * v₀ := ble_iff.1 h2
      norm_num
      exact h3
  exact fun x y z hm hx hy hyz hzb => (out_false hO hm hx hy hyz hzb).elim

theorem tip_cov (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C) (hT : TipLineLemma ws C) (htip : TipOK (NClaim (tablePhi ws)) C w)
    {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : Nat.ble 1048576 (Nat.add a₀ w) = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ := by
  have h0 : 1048576 ≤ a₀ + w := ble_iff.1 h
  have h1 := ang_mono h0
  rw [ang_add, ang_30] at h1
  intro x y z hm hx hy hyz hzb
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  exact tip_claim hC hs hB hT htip hx (by linarith) hy hyz hzb

end leaves

end Cov_

/- ### Joining boxes -/

section join

open Tree_

variable {Φ : ℝ² → ℝ² → ℝ} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}

theorem Cov.a (c : ℕ) (hl : Cov Φ a₀ c u₀ u₁ v₀ v₁) (hr : Cov Φ c a₁ u₀ u₁ v₀ v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt x (ang c) with h1 | h1
  · exact hl x y z ⟨h1, hm.y1, hm.z1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, .inr h1, hm.y0, hm.z0⟩ hx hy hyz hzb

theorem Cov.u (c : ℕ) (hl : Cov Φ a₀ a₁ u₀ c v₀ v₁) (hr : Cov Φ a₀ a₁ c u₁ v₀ v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt y (ang c) with h1 | h1
  · exact hl x y z ⟨hm.x1, h1, hm.z1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, hm.x0, .inr h1, hm.z0⟩ hx hy hyz hzb

theorem Cov.v (c : ℕ) (hl : Cov Φ a₀ a₁ u₀ u₁ v₀ c) (hr : Cov Φ a₀ a₁ u₀ u₁ c v₁) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  rcases le_or_gt z (ang c) with h1 | h1
  · exact hl x y z ⟨hm.x1, hm.y1, h1, hm.x0, hm.y0, hm.z0⟩ hx hy hyz hzb
  · exact hr x y z ⟨hm.x1, hm.y1, hm.z1, hm.x0, hm.y0, .inr h1⟩ hx hy hyz hzb

end join

/- ### Down the tree -/

section main

variable {ws : List WaveCoef} {C : StepConst} {K : LConst}

theorem Cov_.covT_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C) (hA : LineALemma ws C)
    (hT : TipLineLemma ws C) {w : ℕ} (htip : TipOK (NClaim (tablePhi ws)) C w) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), Cov_.covT K w S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .t, _, _, _, _, _, _, h => Cov_.tip_cov hC hs hB hT htip h
  | .l, _, _, _, _, _, _, h => Cov_.leafR_ok hK hC hF hB hA hS h
  | .s, _, _, _, _, _, _, h => Cov_.stripS_ok hK hC hF hA hS h
  | .y, _, _, _, _, _, _, h => Cov_.stripY_ok hK hC hF hA hS h
  | .z, _, _, _, _, _, _, h => Cov_.zeroR_ok hK hC hF hB hA hS h
  | .q _, _, _, _, _, _, _, h => Cov_.stripQ_ok hK hC hF hA hS h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₁ _ _ _ _ _ _ h'.1) (Cov_.covT_ok hK hC hF hs hB hA hT htip hS T₂ _ _ _ _ _ _ h'.2)

/-- The unit triangle: the three shapes on the last level. -/
theorem tipOK_of_tipRB (hK : K.Is C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (h : tipRB K w R = true) : TipOK (NClaim (tablePhi ws)) C w := by
  unfold tipRB hasR at h
  simp only [letN_eq] at h
  obtain ⟨h0, h'⟩ := andB_iff.1 h
  obtain ⟨h1, h0'⟩ := andB_iff.1 h0
  obtain ⟨h2, h3⟩ := andB_iff.1 h0'
  obtain ⟨h4, h''⟩ := andB_iff.1 h'
  obtain ⟨h5, h6⟩ := andB_iff.1 h''
  have hS := Cov_.insRecs_all R hR
  have hn := tipN_ok (C := C) hK (ble_iff.1 h3)
  have w1 : 1 ≤ w := ble_iff.1 h1
  have w2 : w ≤ 256 := ble_iff.1 h2
  have e0 : (2 : ℕ) ^ 20 - w = Nat.sub 1048576 w := by norm_num
  have e1 : Nat.sub 1048576 w = 1048576 - w := rfl
  unfold TipOK
  rw [e0]
  exact ⟨w1, w2.trans (by norm_num), Cov_.hasT_pt hS (by rw [e1]; omega) h4 hn, Cov_.hasT_pt hS (by rw [e1]; omega) h5 hn,
    Cov_.hasT_pt hS (by rw [e1]; omega) h6 hn⟩

/-- **One box** with a tree and records of its own (`R'`); the unit triangle is checked with `R`, once for the whole table. -/
theorem cov_of_covB (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hs : ClaimSymm (tablePhi ws)) {w : ℕ}
    (ht : TipOK (NClaim (tablePhi ws)) C w) {R' : List Rec} (hR' : ∀ r ∈ R', r.Claim (tablePhi ws)) {T : LvT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (h : covB K w R' T a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ :=
  Cov_.covT_ok hK hC (StepBounds.four_self hC hws) hs (lineBLemma hC) (lineALemma hC hws hG) (tipLineLemma hC) ht (Cov_.insRecs_all R' hR') T _ _ _ _ _ _ h

open Tree_ in
/-- **All sorted shapes** from the box that holds them. -/
theorem sortedCert_of_cov (h : Cov (tablePhi ws) 0 1048576 0 1572864 0 1572864) : SortedCert (tablePhi ws) := by
  intro x y ω α A₁ A₂ A₃ _ _ _ _ _ _ hsh h12 h23
  obtain ⟨h0, h1, h2, h3, hsum⟩ := hsh
  have e3 : A₃ = π - A₁ - A₂ := by linarith
  subst e3
  have r1 : ang 1572864 = π / 4 := by
    rw [ang]
    norm_num
    ring
  have hroot : Mem ⟨0, 1048576, 0, 1572864, 0, 1572864⟩ (α - π / 6) (A₁ - α) (A₂ - α) := by
    refine ⟨?_, ?_, ?_, .inl rfl, .inl rfl, .inl rfl⟩
    · change α - π / 6 ≤ ang 1048576
      rw [ang_30]
      linarith
    · change A₁ - α ≤ ang 1572864
      rw [r1]
      linarith
    · change A₂ - α ≤ ang 1572864
      rw [r1]
      linarith
  have h' := h _ _ _ hroot (by linarith) (by linarith) (by linarith) (by linarith)
  rw [RClaim, show π / 6 + (α - π / 6) = α by ring, show α + (A₁ - α) = A₁ by ring, show α + (A₂ - α) = A₂ by ring] at h'
  have h4 := h' (x • e 0 + y • e (π / 3)) ω
  rwa [sub_zero, excess] at h4

/-- **Records cover all sorted shapes.** -/
theorem sortedCert_of_records (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hs : ClaimSymm (tablePhi ws)) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} {T : LvT} (ht : tipRB K w R = true)
    (h : covB K w R T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  sortedCert_of_cov (cov_of_covB hK hC hG hws hs (tipOK_of_tipRB hK hR ht) hR h)

/-- A record with `b₁` and `b₂` exchanged. -/
def Rec.swap (r : Rec) : Rec := ⟨r.a, r.v₀, r.v₁, r.u₀, r.u₁, r.m⟩

theorem Rec.claim_swap {Φ : ℝ² → ℝ² → ℝ} (hs : ClaimSymm Φ) {r : Rec} (h : r.Claim Φ) : r.swap.Claim Φ := by
  intro y z y0 y1 z0 z1 hsum
  change 3 * ang r.a + y + z ≤ π / 2 at hsum
  exact hs _ _ _ _ (h z y z0 z1 y0 y1 (by linarith))

end main

end

end E99Hoop.Slim.S04
