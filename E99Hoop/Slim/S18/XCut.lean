module

public import E99Hoop.Slim.S02.LevS

@[expose] public section

/-!
# The transform over the positions: the statement between its two halves (for S02's `XStmt`)

Named statements only. `groupZ` makes from the pack `Z` the rows `Y_p` of one group of waves at all positions `y`; `posL` joins the groups at every `x`.
The digits of `Z` are `z + 2^bw`; what this bias brings, `bY`, is the same for the pack `Z0` with `z = 0`, and `tdOf` takes it off.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S18

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev

noncomputable section

/-- **The integer cosines and sines** of the positions: `N = 2H`, `H` even. The certified sines are right to 512 units of `2^-160` only, so `|ct| ≤ tt` needs a
bound of `tt` (in use: `2^16`). -/
def CsStmt : Prop := ∀ tt H : ℕ, 0 < H → 2 ∣ H → 2 * H ∣ 12582912 → tt ≤ 2 ^ 140 →
  ctN tt (2 * H) 0 = tt ∧ snN tt (2 * H) 0 = 0 ∧
  (∀ k : ℕ, |ctN tt (2 * H) k| ≤ tt ∧ |snN tt (2 * H) k| ≤ tt ∧ ctN tt (2 * H) (k + H) = -ctN tt (2 * H) k ∧ snN tt (2 * H) (k + H) = -snN tt (2 * H) k) ∧
  ∀ k : ℕ, (nthL (SI.mk false 0) (cosL tt (Nat.mul 2 H)) (Nat.mod k (Nat.mul 2 H))).z = ctN tt (2 * H) k ∧
    (nthL (SI.mk false 0) (sinL tt (Nat.mul 2 H)) (Nat.mod k (Nat.mul 2 H))).z = snN tt (2 * H) k

/-- What the bias `2^bw` of the digits brings in the row `p` at the position `y` (the same in both parts). -/
def bY (l : LP) (groups : List (List PairCert.Wave)) (p y : ℕ) : ℤ :=
  2 ^ l.bw * ∑ i ∈ Finset.range (waveNum groups p), (ctN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
    ((groups.getD p []).getD i ⟨0, true⟩).sg * snN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y))

/-- `Y_p(y, j)` for the digits `z`. -/
def Yz (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (p y j : ℕ) : ℤ × ℤ :=
  Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j

/-- `kY` of `conT`. -/
def kY (l : LP) : ℕ := 2 ^ (l.bw + 4) * l.tt

/-- The data of the group `p`, as `tdOf` makes them. -/
def gdP (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (p : ℕ) : GD :=
  gdOf (Nat.mul P.F (Nat.mul P.c P.nc)) l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (groups.getD p []) (slot0 groups p)

/-- **The rows of one group** at all positions `y < 2H`, the lanes `y·R + r`, `r < R = n + ext`: the digits `Y_p(y, r mod n) + bY + 2 kY`, both parts. -/
def GroupStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z ext : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → l.tt ≤ 2 ^ 140 →
  ext ≤ P.n → ZHolds P l groups Z z → ∀ p < 5,
    IsPack P.F (2 * l.H * (P.n + ext)) (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).re
        (fun D => (Yz l groups z p (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + bY l groups p (D / (P.n + ext)) + 2 * kY l) ∧
      IsPack P.F (2 * l.H * (P.n + ext)) (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).im
        (fun D => (Yz l groups z p (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2 + bY l groups p (D / (P.n + ext)) + 2 * kY l) ∧
      ∀ y < 2 * l.H, ∀ j < P.n, |(Yz l groups z p y j).1 + bY l groups p y| ≤ 2 * kY l ∧ |(Yz l groups z p y j).2 + bY l groups p y| ≤ 2 * kY l

end

end E99Hoop.Slim.S18
