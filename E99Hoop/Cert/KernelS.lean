module

public import E99Hoop.Cert.Kernel

@[expose] public section

/-!
# The constants without large powers (push PAIRCERT)

The kernel of Lean 4.33 refuses to evaluate `Nat.pow` when the result has more than `2^24` bits (other operations have no such limit). The three numbers of `Par.con` with
`48·(n + 3)·F` bits pass it for `F = 128` from 3072 turns on. `Par.conS` makes them with a shift; it is equal to `Par.con`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- `rep` with `1 <<< (w k)` in the place of `2^(w k)`. -/
def repS (w k : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w k)) 1) (Nat.sub (Nat.pow 2 w) 1)

theorem repS_eq (w k : Nat) : repS w k = rep w k := by
  have h : Nat.shiftLeft 1 (Nat.mul w k) = Nat.pow 2 (Nat.mul w k) := by
    show 1 <<< (Nat.mul w k) = 2 ^ (Nat.mul w k)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold repS rep
  rw [h]

/-- The constants, for any number of turns. -/
def Par.conS (P : Par) : Con :=
  { P.con with
    rA := repS P.F (Nat.mul 48 (Nat.add (Nat.mul P.c P.nc) 3))
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (repS P.F (Nat.mul 48 (Nat.add (Nat.mul P.c P.nc) 3)))
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (repS P.F (Nat.mul 48 (Nat.mul P.c P.nc))) }

theorem Par.conS_eq (P : Par) : P.conS = P.con := by
  unfold Par.conS
  rw [repS_eq, repS_eq]
  rfl

end E99Hoop.PairCert
