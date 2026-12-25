module

public import E99Hoop.Slim.S04.Join

@[expose] public section

/-!
# The records of all chunks, compared by the kernel

`recsB R l`: the literals `R` are the records of the panels `l`, one after another; `recsJ_of`: then `R = recsJ L`. In the place of `rfl`, which runs into the recursion limit of the
elaborator on some hundred records.
-/

set_option autoImplicit false

open E99Hoop.PairCert

namespace E99Hoop.Slim.S04

/-- Two records are the same. -/
def recEqB (r s : Rec) : Bool :=
  andB (andB (andB (Nat.beq r.a s.a) (Nat.beq r.u₀ s.u₀)) (andB (Nat.beq r.u₁ s.u₁) (Nat.beq r.v₀ s.v₀))) (andB (Nat.beq r.v₁ s.v₁) (Nat.beq r.m s.m))

theorem recEqB_ok {r s : Rec} (h : recEqB r s = true) : r = s := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨a1, a2⟩ := andB_iff.1 h3
  obtain ⟨a3, a4⟩ := andB_iff.1 h4
  obtain ⟨a5, a6⟩ := andB_iff.1 h2
  cases r
  cases s
  have b1 := Nat.eq_of_beq_eq_true a1
  have b2 := Nat.eq_of_beq_eq_true a2
  have b3 := Nat.eq_of_beq_eq_true a3
  have b4 := Nat.eq_of_beq_eq_true a4
  have b5 := Nat.eq_of_beq_eq_true a5
  have b6 := Nat.eq_of_beq_eq_true a6
  simp only at b1 b2 b3 b4 b5 b6
  subst b1 b2 b3 b4 b5 b6
  rfl

/-- The literals `R` are the records of the panels, one after another. -/
def recsB (R : List Rec) : List PanE → Bool :=
  @List.rec Rec (fun _ => List PanE → Bool) (fun l => @List.rec PanE (fun _ => Bool) true (fun _ _ _ => false) l)
    (fun r _ ih l => @List.rec PanE (fun _ => Bool) false (fun e t _ => andB (recEqB r e.toRec) (ih t)) l) R

theorem recsB_ok : ∀ (R : List Rec) (l : List PanE), recsB R l = true → R = l.map PanE.toRec
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], h => absurd (show false = true from h) Bool.false_ne_true
  | r :: R, e :: l, h => by
    have h' : andB (recEqB r e.toRec) (recsB R l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    rw [List.map_cons, ← recsB_ok R l h2, ← recEqB_ok h1]

/-- **The literals are the records of all chunks.** -/
theorem recsJ_of {R : List Rec} {L : List (List (List PanE))} (h : recsB R L.flatten.flatten = true) : R = recsJ L := recsB_ok R _ h

end E99Hoop.Slim.S04
